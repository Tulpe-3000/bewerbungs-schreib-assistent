"""Deterministic layout extraction for CV imports (contract cv-extraction 1.0).

Two word sources feed one parser:

* text layer:  ``pdftotext -bbox-layout`` (poppler) gives words with boxes in
  PDF points; they are scaled to the rendered page-image size so blocks and
  page images share one coordinate system.
* OCR:         ``tesseract … tsv`` (system package, ``-l deu+eng``) gives words
  with boxes in image pixels and a confidence per word.

Words → lines → blocks → columns → reading order. No interpretation of facts;
that is ``cv_import_contract.py normalize-extraction``. Nothing leaves the
process except the JSON written to ``--output``; images are read only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import statistics
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any
from xml.etree import ElementTree

CONTRACT = "cv-extraction"
CONTRACT_VERSION = "1.0"
MAX_PAGES = 30
MAX_BLOCKS_PER_PAGE = 400
MAX_LINE_CHARS = 2000
DEFAULT_MIN_CHARS_PER_PAGE = 200
DEFAULT_LANGUAGES = "deu+eng"
TESSERACT_TIMEOUT_S = 60
PDFTOTEXT_TIMEOUT_S = 30
DATE_TOKEN = r"(?:\d{4}(?:[-/.](?:0?[1-9]|1[0-2]))?|(?:0?[1-9]|1[0-2])[-/.]\d{4}|heute|aktuell|present|current)"
DATE_LINE = re.compile(rf"^\s*{DATE_TOKEN}\s*(?:-|–|—|bis|to)\s*{DATE_TOKEN}\b", re.IGNORECASE)
BULLET = re.compile(r"^\s*(?:[•\-–—*▪●○◦■□➢➤►▶]|\d{1,2}[.)])\s+")
CONTACT = re.compile(r"(?:@|https?://|www\.|\+?\d[\d\s/()-]{7,}\d|\b\d{5}\s+\S)")
HEADING_ALIASES: dict[str, str] = {
    "profil": "profile", "profile": "profile", "über mich": "profile", "zusammenfassung": "profile", "summary": "profile", "stärken": "profile",
    "kontakt": "contact", "contact": "contact", "adresse": "contact", "persönliche daten": "contact", "geburtsdaten": "contact",
    "telefon": "contact", "e-mail": "contact", "email": "contact", "homepage": "contact", "web": "contact",
    "berufserfahrung": "employment", "beruflicher werdegang": "employment", "berufliche stationen": "employment", "erfahrung": "employment",
    "praxis": "employment", "experience": "employment", "employment": "employment", "work experience": "employment", "werdegang": "employment",
    "projekte": "project", "projects": "project",
    "ausbildung": "education", "aus- und weiterbildung": "education", "studium": "education", "bildung": "education", "education": "education",
    "kenntnisse": "skill", "fähigkeiten": "skill", "skills": "skill", "technologien": "skill", "technologies": "skill", "kompetenzen": "skill",
    "it-kenntnisse": "skill", "branchen": "skill", "security / iam": "skill", "tests / qualität": "skill", "open source / ki": "skill",
    "zertifikate": "certification", "certifications": "certification", "certificates": "certification", "weiterbildung": "certification",
    "sprachen": "language", "languages": "language",
    "interessen": "additional", "hobbys": "additional", "sonstiges": "additional", "additional": "additional",
}


class LayoutError(Exception):
    def __init__(self, code: str, detail: str) -> None:
        super().__init__(detail)
        self.code = code


@dataclass
class Word:
    x: float
    y: float
    w: float
    h: float
    text: str
    conf: float = 1.0


@dataclass
class Line:
    words: list[Word]

    @property
    def x(self) -> float: return min(w.x for w in self.words)
    @property
    def y(self) -> float: return min(w.y for w in self.words)
    @property
    def x2(self) -> float: return max(w.x + w.w for w in self.words)
    @property
    def y2(self) -> float: return max(w.y + w.h for w in self.words)
    @property
    def h(self) -> float: return self.y2 - self.y
    @property
    def text(self) -> str: return " ".join(w.text for w in self.words if w.text)
    @property
    def conf(self) -> float: return statistics.fmean(w.conf for w in self.words) if self.words else 0.0


@dataclass
class Block:
    lines: list[Line]
    source: str = "text-layer"
    column: str = ""
    kind: str = "unknown"
    order: int = 0
    id: str = ""

    @property
    def x(self) -> float: return min(line.x for line in self.lines)
    @property
    def y(self) -> float: return min(line.y for line in self.lines)
    @property
    def x2(self) -> float: return max(line.x2 for line in self.lines)
    @property
    def y2(self) -> float: return max(line.y2 for line in self.lines)


@dataclass
class Page:
    number: int
    width: int
    height: int
    blocks: list[Block] = field(default_factory=list)
    text_chars: int = 0
    columns: list[dict[str, Any]] = field(default_factory=list)


# --- word sources -----------------------------------------------------------

def text_layer_pages(pdf: Path, page_sizes: list[tuple[int, int]] | None) -> list[Page]:
    executable = shutil.which("pdftotext")
    if not executable:
        raise LayoutError("extractor_unavailable", "pdftotext (poppler-utils) is required for the text layer")
    try:
        result = subprocess.run([executable, "-enc", "UTF-8", "-bbox-layout", "-l", str(MAX_PAGES), str(pdf), "-"],
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=PDFTOTEXT_TIMEOUT_S, check=False)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise LayoutError("extraction_failed", "pdftotext failed or timed out") from exc
    if result.returncode != 0:
        raise LayoutError("extraction_failed", "pdftotext rejected the PDF")
    return parse_bbox_layout(result.stdout.decode("utf-8", errors="replace"), page_sizes)


def parse_bbox_layout(xhtml: str, page_sizes: list[tuple[int, int]] | None) -> list[Page]:
    """Parses pdftotext -bbox-layout XHTML into pages with block/line/word boxes (scaled to image pixels)."""
    try:
        root = ElementTree.fromstring(re.sub(r"<!DOCTYPE[^>]*>", "", xhtml, count=1))
    except ElementTree.ParseError as exc:
        raise LayoutError("extraction_failed", "pdftotext layout output is not well-formed") from exc
    ns = {"x": "http://www.w3.org/1999/xhtml"}
    pages: list[Page] = []
    for index, page_node in enumerate(root.iter("{http://www.w3.org/1999/xhtml}page")):
        if index >= MAX_PAGES:
            break
        pw, ph = float(page_node.get("width", "0")), float(page_node.get("height", "0"))
        if pw <= 0 or ph <= 0:
            raise LayoutError("extraction_failed", "page without geometry")
        target = page_sizes[index] if page_sizes and index < len(page_sizes) else (round(pw * 2), round(ph * 2))
        scale_x, scale_y = target[0] / pw, target[1] / ph
        page = Page(number=index + 1, width=target[0], height=target[1])
        for block_node in page_node.iter("{http://www.w3.org/1999/xhtml}block"):
            lines: list[Line] = []
            for line_node in block_node.findall("x:line", ns):
                words = []
                for word_node in line_node.findall("x:word", ns):
                    text = (word_node.text or "").strip()
                    if not text:
                        continue
                    x1, y1 = float(word_node.get("xMin", "0")) * scale_x, float(word_node.get("yMin", "0")) * scale_y
                    x2, y2 = float(word_node.get("xMax", "0")) * scale_x, float(word_node.get("yMax", "0")) * scale_y
                    words.append(Word(x1, y1, max(1.0, x2 - x1), max(1.0, y2 - y1), text))
                if words:
                    lines.append(Line(words))
            if lines:
                page.blocks.append(Block(lines, source="text-layer"))
        page.text_chars = sum(len(line.text) for block in page.blocks for line in block.lines)
        pages.append(page)
    return pages


def ocr_pages(images: list[Path], languages: str, page_sizes: list[tuple[int, int]] | None) -> list[Page]:
    executable = shutil.which("tesseract")
    if not executable:
        raise LayoutError("ocr_unavailable", "tesseract is required for OCR")
    pages: list[Page] = []
    for index, image in enumerate(images[:MAX_PAGES]):
        try:
            result = subprocess.run([executable, str(image), "stdout", "-l", languages, "--psm", "3", "tsv"],
                                    stdin=subprocess.DEVNULL, capture_output=True, timeout=TESSERACT_TIMEOUT_S, check=False)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise LayoutError("ocr_failed", f"tesseract failed or timed out on page {index + 1}") from exc
        if result.returncode != 0:
            raise LayoutError("ocr_failed", f"tesseract rejected page {index + 1}")
        size = page_sizes[index] if page_sizes and index < len(page_sizes) else None
        pages.append(parse_tesseract_tsv(result.stdout.decode("utf-8", errors="replace"), index + 1, size))
    return pages


def parse_tesseract_tsv(tsv: str, number: int, size: tuple[int, int] | None) -> Page:
    """Groups tesseract TSV words (level 5) into lines by block/paragraph/line numbers."""
    rows = tsv.splitlines()
    if not rows:
        raise LayoutError("ocr_failed", "empty OCR output")
    header = rows[0].split("\t")
    index = {name: position for position, name in enumerate(header)}
    required = ["level", "page_num", "block_num", "par_num", "line_num", "left", "top", "width", "height", "conf", "text"]
    if any(name not in index for name in required):
        raise LayoutError("ocr_failed", "unexpected OCR output format")
    width = height = 0
    grouped: dict[tuple[int, int, int], list[Word]] = {}
    for row in rows[1:]:
        cells = row.split("\t")
        if len(cells) < len(header):
            continue
        level = int(cells[index["level"]])
        left, top = int(cells[index["left"]]), int(cells[index["top"]])
        w, h = int(cells[index["width"]]), int(cells[index["height"]])
        if level == 1:
            width, height = w, h
            continue
        if level != 5:
            continue
        text = cells[index["text"]].strip()
        conf = float(cells[index["conf"]])
        if not text or conf < 0:
            continue
        key = (int(cells[index["block_num"]]), int(cells[index["par_num"]]), int(cells[index["line_num"]]))
        grouped.setdefault(key, []).append(Word(left, top, max(1, w), max(1, h), text, max(0.0, min(1.0, conf / 100))))
    if size:
        width, height = size
    if width <= 0 or height <= 0:
        raise LayoutError("ocr_failed", "OCR output without page geometry")
    page = Page(number=number, width=width, height=height)
    by_paragraph: dict[tuple[int, int], list[Line]] = {}
    for key in sorted(grouped):
        words = sorted(grouped[key], key=lambda word: word.x)
        by_paragraph.setdefault((key[0], key[1]), []).append(Line(words))
    for lines in by_paragraph.values():
        page.blocks.append(Block(lines, source="ocr"))
    page.text_chars = sum(len(line.text) for block in page.blocks for line in block.lines)
    return page


# --- layout analysis --------------------------------------------------------

def split_blocks(page: Page) -> None:
    """Re-cuts blocks so that headings and date lines start their own block; keeps wrapped prose together."""
    lines = [line for block in page.blocks for line in block.lines]
    sources = {id(line): block.source for block in page.blocks for line in block.lines}
    if not lines:
        return
    median_h = statistics.median(line.h for line in lines) or 1.0
    blocks: list[Block] = []
    for block in page.blocks:
        current: list[Line] = []
        previous: Line | None = None
        for line in block.lines:
            starts_new = False
            if previous is not None:
                gap = line.y - previous.y2
                # A line ending in a hyphen or comma continues on the next line; never cut there.
                continues = previous.text.rstrip().endswith(("-", ","))
                if not continues and (gap > 0.9 * median_h or DATE_LINE.match(line.text) or is_heading_line(line, median_h)
                                      or is_heading_line(previous, median_h) or BULLET.match(line.text) or DATE_LINE.match(previous.text)):
                    starts_new = True
            if starts_new and current:
                blocks.append(Block(current, source=block.source))
                current = []
            current.append(line)
            previous = line
        if current:
            blocks.append(Block(current, source=block.source))
    page.blocks = blocks[:MAX_BLOCKS_PER_PAGE]
    del sources


def is_heading_line(line: Line, median_h: float) -> bool:
    text = line.text.strip()
    if not text or len(text) > 60 or len(text.split()) > 6:
        return False
    if DATE_LINE.match(text) or BULLET.match(text) or CONTACT.search(text):
        return False
    normalized = re.sub(r"[:\s]+$", "", text).casefold()
    if normalized in HEADING_ALIASES:
        return True
    if text.endswith((".", ",", ";")):
        return False
    letters = [c for c in text if c.isalpha()]
    # Short all-caps tokens (SQL, AWS) are content, not headings; real headings are longer or taller.
    upper = letters and all(c.isupper() for c in letters) and len(letters) >= 5
    return bool(upper or line.h > 1.25 * median_h)


def detect_columns(page: Page) -> None:
    """Splits the page at near-empty vertical strips (gutters) into up to three zones.

    Lines are projected onto the x axis weighted by their height. A gutter is a
    strip of at least 1.5 % page width whose per-pixel weight stays below a
    small tolerance (stray commas or hyphens), located between 12 % and 88 % of
    the width. A zone that consists only of date lines hangs to the left of
    its entries and is merged into the zone on its right; zones with too little
    text merge into their neighbour. The narrower of two remaining zones is the
    sidebar.
    """
    lines = [line for block in page.blocks for line in block.lines]
    single = [{"id": f"p{page.number}c1", "x": 0, "width": page.width, "role": "main"}]

    def assign(columns: list[dict[str, Any]]) -> None:
        page.columns = columns
        for block in page.blocks:
            centre = (block.x + block.x2) / 2
            block.column = next((column["id"] for column in columns if centre < column["x"] + column["width"]), columns[-1]["id"])

    if len(lines) < 4:
        assign(single)
        return
    width = max(1, page.width)
    weight = [0.0] * (width + 1)
    for line in lines:
        x1, x2 = max(0, int(line.x)), min(width, int(line.x2))
        for x in range(x1, x2):
            weight[x] += line.h
    median_h = statistics.median(line.h for line in lines) or 1.0
    tolerance = 2.5 * median_h  # at most about two stray glyph rows per pixel column
    strips: list[tuple[int, int]] = []
    run_start: int | None = None
    lo, hi = int(0.12 * width), int(0.88 * width)
    for x in range(lo, hi + 1):
        empty = weight[x] <= tolerance
        if empty and run_start is None:
            run_start = x
        elif (not empty or x == hi) and run_start is not None:
            if x - run_start >= 0.015 * width:
                strips.append((run_start, x))
            run_start = None
    boundaries = [(a + b) // 2 for a, b in strips][:3]
    if not boundaries:
        assign(single)
        return
    edges = [0, *boundaries, width]
    zones = [{"x": edges[i], "width": edges[i + 1] - edges[i]} for i in range(len(edges) - 1)]

    def zone_lines(zone: dict[str, Any]) -> list[Line]:
        return [line for line in lines if zone["x"] <= (line.x + line.x2) / 2 < zone["x"] + zone["width"]]

    total_chars = sum(len(line.text) for line in lines) or 1
    changed = True
    while changed and len(zones) > 1:
        changed = False
        for index, zone in enumerate(zones):
            members = zone_lines(zone)
            chars = sum(len(line.text) for line in members)
            dates = sum(1 for line in members if DATE_LINE.match(line.text))
            hanging_dates = members and dates / len(members) >= 0.6 and index + 1 < len(zones)
            weak = len(members) < 3 or chars / total_chars < 0.12
            if hanging_dates or weak:
                target = index + 1 if (hanging_dates or index + 1 < len(zones)) else index - 1
                if hanging_dates:
                    target = index + 1
                keep = zones[target]
                merged = {"x": min(zone["x"], keep["x"]), "width": zone["width"] + keep["width"]}
                zones = [merged if i == min(index, target) else z for i, z in enumerate(zones) if i != max(index, target)]
                changed = True
                break
    if len(zones) == 1:
        assign(single)
        return
    zones = zones[:4]
    narrowest = min(range(len(zones)), key=lambda i: zones[i]["width"])
    columns = [{"id": f"p{page.number}c{i + 1}", "x": zone["x"], "width": zone["width"], "role": "side" if i == narrowest and len(zones) == 2 else "main"}
               for i, zone in enumerate(zones)]
    assign(columns)


def merge_rows(page: Page) -> None:
    """Joins blocks of one column that sit on the same visual row (e.g. a date and the entry title beside it)."""
    merged: list[Block] = []
    for column in page.columns:
        members = sorted((block for block in page.blocks if block.column == column["id"]), key=lambda block: (block.y, block.x))
        for block in members:
            if merged and merged[-1].column == block.column:
                last = merged[-1]
                overlap = min(last.y2, block.y2) - max(last.y, block.y)
                if overlap > 0.5 * min(last.y2 - last.y, block.y2 - block.y) and len(last.lines) <= 2 and len(block.lines) <= 2:
                    rows: list[Line] = []
                    for line in sorted(last.lines + block.lines, key=lambda line: (line.y, line.x)):
                        if rows and min(rows[-1].y2, line.y2) - max(rows[-1].y, line.y) > 0.5 * min(rows[-1].h, line.h):
                            rows[-1] = Line(sorted(rows[-1].words + line.words, key=lambda word: word.x))
                        else:
                            rows.append(line)
                    last.lines = rows
                    continue
            merged.append(Block(list(block.lines), source=block.source, column=block.column))
    page.blocks = merged


def classify(block: Block, median_h: float) -> str:
    first = block.lines[0].text.strip()
    if DATE_LINE.match(first):
        return "date-line"
    if len(block.lines) == 1 and is_heading_line(block.lines[0], median_h):
        return "heading"
    if BULLET.match(first):
        return "list-item"
    if len(block.lines) <= 3 and CONTACT.search(first):
        return "contact"
    return "paragraph"


def order_blocks(page: Page) -> None:
    lines = [line for block in page.blocks for line in block.lines]
    median_h = statistics.median(line.h for line in lines) if lines else 1.0
    ordered: list[Block] = []
    for column in page.columns:
        members = [block for block in page.blocks if block.column == column["id"]]
        members.sort(key=lambda block: (round(block.y / max(median_h, 1.0)), block.x))
        ordered.extend(members)
    counters: dict[str, int] = {}
    for position, block in enumerate(ordered):
        counters[block.column] = counters.get(block.column, 0) + 1
        block.order = position
        block.id = f"{block.column}b{counters[block.column]:02d}"
        block.kind = classify(block, median_h)
    page.blocks = ordered


def merge_sources(text_pages: list[Page], ocr: list[Page]) -> list[Page]:
    """Per page: keep the text layer where it is substantial, otherwise the OCR result."""
    merged: list[Page] = []
    for index in range(max(len(text_pages), len(ocr))):
        text_page = text_pages[index] if index < len(text_pages) else None
        ocr_page = ocr[index] if index < len(ocr) else None
        if text_page and (not ocr_page or text_page.text_chars >= ocr_page.text_chars * 0.8):
            merged.append(text_page)
        elif ocr_page:
            merged.append(ocr_page)
    return merged


def build_document(pages: list[Page], *, sha256: str, file_name: str | None, kind: str, engine: str, languages: list[str],
                   trigger: str, text_layer_chars: int, warnings: list[str]) -> dict[str, Any]:
    document: dict[str, Any] = {
        "contract": CONTRACT, "contractVersion": CONTRACT_VERSION,
        "source": {"kind": kind, "sha256": sha256, **({"fileName": file_name[:200]} if file_name else {}), "engine": engine[:120],
                   "languages": languages[:4], "ocrTriggered": trigger, "textLayerChars": min(text_layer_chars, 2_000_000)},
        "pages": [], "headings": [], "warnings": [],
    }
    for page in pages:
        split_blocks(page)
        detect_columns(page)
        merge_rows(page)
        order_blocks(page)
        entry = {"page": page.number, "width": page.width, "height": page.height, "columns": page.columns, "blocks": []}
        for block in page.blocks:
            x, y = max(0, int(block.x)), max(0, int(block.y))
            w, h = max(1, min(page.width - x, int(round(block.x2 - block.x)))), max(1, min(page.height - y, int(round(block.y2 - block.y))))
            lines = [re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", line.text)[:MAX_LINE_CHARS] for line in block.lines]
            entry["blocks"].append({"id": block.id, "column": block.column, "order": block.order, "kind": block.kind,
                                    "bbox": [x, y, w, h], "confidence": round(statistics.fmean(line.conf for line in block.lines), 3), "lines": lines})
            if block.kind == "heading":
                text = lines[0].strip()
                section = HEADING_ALIASES.get(re.sub(r"[:\s]+$", "", text).casefold(), "unknown")
                document["headings"].append({"block": block.id, "text": text[:200], "section": section})
        document["pages"].append(entry)
    document["warnings"] = [w[:500] for w in warnings][:100]
    if not any(page["blocks"] for page in document["pages"]):
        document["warnings"].append("no_text_blocks")
    return document


def run(args: argparse.Namespace) -> dict[str, Any]:
    page_sizes = None
    if args.page_sizes:
        page_sizes = []
        for item in args.page_sizes.split(","):
            w, h = item.lower().split("x")
            page_sizes.append((max(1, int(round(float(w)))), max(1, int(round(float(h))))))
    warnings: list[str] = []
    text_pages: list[Page] = []
    engine_parts: list[str] = []
    if args.pdf:
        text_pages = text_layer_pages(Path(args.pdf), page_sizes)
        engine_parts.append("pdftotext-bbox-layout")
    text_chars = sum(page.text_chars for page in text_pages)
    per_page = text_chars / max(1, len(text_pages)) if text_pages else 0
    images = [Path(item) for item in (args.images or [])]
    trigger = "none"
    if args.ocr_mode == "always" and images:
        trigger = "always"
    elif args.ocr_mode == "auto" and images:
        if not text_pages:
            trigger = "image" if not args.pdf else "missing-text-layer"
        elif per_page < args.min_chars:
            trigger = "thin-text-layer"
    ocr: list[Page] = []
    languages = args.languages.split("+")
    if trigger != "none":
        ocr = ocr_pages(images, args.languages, page_sizes or [(page.width, page.height) for page in text_pages] or None)
        engine_parts.append(f"tesseract-{args.languages}")
    elif args.ocr_mode != "off" and not text_pages and not images:
        raise LayoutError("no_input", "neither a PDF nor page images were given")
    if trigger != "none" and text_pages:
        kind = "text-layer+ocr"
        pages = merge_sources(text_pages, ocr)
    elif trigger != "none":
        kind, pages = "ocr", ocr
    else:
        kind, pages = "text-layer", text_pages
    if not pages:
        warnings.append("no_pages")
    sha256 = args.sha256 or (hashlib.sha256(Path(args.pdf).read_bytes()).hexdigest() if args.pdf else hashlib.sha256(b"".join(Path(i).read_bytes() for i in images)).hexdigest())
    return build_document(pages, sha256=sha256, file_name=args.file_name, kind=kind, engine=" + ".join(engine_parts) or "none",
                          languages=languages, trigger=trigger, text_layer_chars=text_chars, warnings=warnings)


def main() -> int:
    parser = argparse.ArgumentParser(description="cv-extraction layout parser (text layer and/or OCR)")
    parser.add_argument("--pdf", help="PDF with a text layer (pdftotext -bbox-layout)")
    parser.add_argument("--images", nargs="*", help="rendered page images for OCR (PNG), in page order")
    parser.add_argument("--page-sizes", help="image sizes per page as WxH,WxH (scales text-layer boxes to image pixels)")
    parser.add_argument("--languages", default=DEFAULT_LANGUAGES)
    parser.add_argument("--ocr-mode", choices=["auto", "always", "off"], default="auto")
    parser.add_argument("--min-chars", type=int, default=DEFAULT_MIN_CHARS_PER_PAGE, help="text-layer characters per page below which OCR runs (auto)")
    parser.add_argument("--sha256", help="sha256 of the original document (defaults to the input bytes)")
    parser.add_argument("--file-name")
    parser.add_argument("--output", required=True, help="output path or - for stdout")
    args = parser.parse_args()
    try:
        document = run(args)
    except LayoutError as error:
        payload = {"contract": CONTRACT, "contract_version": CONTRACT_VERSION, "status": "rejected", "error": {"code": error.code, "safe_detail": str(error)}}
        sys.stdout.write(json.dumps(payload) + "\n")
        return 1
    text = json.dumps(document, ensure_ascii=False)
    if args.output == "-":
        sys.stdout.write(text + "\n")
    else:
        Path(args.output).write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
