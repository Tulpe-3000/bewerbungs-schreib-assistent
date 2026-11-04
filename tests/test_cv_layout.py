"""Synthetic layout fixtures only; no personal data."""
import json
import unittest

from scripts import cv_layout
from scripts.cv_import_contract import extraction_to_lines, normalize_extraction_document


def word(x, y, w, h, text):
    return f'<word xMin="{x}" yMin="{y}" xMax="{x + w}" yMax="{y + h}">{text}</word>'


def line(words):
    xs = [float(w.split('xMin="')[1].split('"')[0]) for w in words]
    ys = [float(w.split('yMin="')[1].split('"')[0]) for w in words]
    xe = [float(w.split('xMax="')[1].split('"')[0]) for w in words]
    ye = [float(w.split('yMax="')[1].split('"')[0]) for w in words]
    return f'<line xMin="{min(xs)}" yMin="{min(ys)}" xMax="{max(xe)}" yMax="{max(ye)}">{"".join(words)}</line>'


def block(lines):
    return f'<block xMin="0" yMin="0" xMax="0" yMax="0">{"".join(lines)}</block>'


def two_column_page():
    """A sidebar (x 30-180) with a heading and wrapped skills, a main column (x 260-560) with a date entry and bullets."""
    side = [
        block([line([word(30, 40, 60, 12, "Kenntnisse")])]),
        block([line([word(30, 60, 40, 10, "Java,"), word(75, 60, 50, 10, "Spring,")]), line([word(30, 74, 70, 10, "Testauto-")]), line([word(30, 88, 40, 10, "matisierung")])]),
        block([line([word(30, 120, 60, 12, "Sprachen")])]),
        block([line([word(30, 140, 60, 10, "Deutsch")]), line([word(30, 154, 60, 10, "Englisch")])]),
    ]
    main = [
        block([line([word(260, 40, 140, 14, "BERUFSERFAHRUNG")])]),
        block([line([word(260, 70, 30, 10, "03/2024"), word(292, 70, 6, 10, "-"), word(300, 70, 30, 10, "03/2025")])]),
        block([line([word(340, 70, 80, 10, "Beispiel"), word(425, 70, 40, 10, "GmbH"), word(470, 70, 6, 10, "-"), word(480, 70, 70, 10, "Entwicklung")])]),
        block([line([word(260, 90, 10, 10, "•"), word(275, 90, 100, 10, "Backend"), word(380, 90, 40, 10, "mit")]), line([word(275, 104, 60, 10, "Java.")])]),
        block([line([word(260, 130, 140, 14, "AUSBILDUNG")])]),
        block([line([word(260, 150, 30, 10, "09/1998"), word(292, 150, 6, 10, "-"), word(300, 150, 30, 10, "06/2001"), word(340, 150, 100, 10, "Ausbildung"), word(445, 150, 30, 10, "bei"), word(480, 150, 30, 10, "der")])]),
        block([line([word(340, 164, 50, 10, "Firma"), word(395, 164, 60, 10, "Muster"), word(460, 164, 20, 10, "in"), word(485, 164, 60, 10, "Beispielstadt")])]),
    ]
    return f'<?xml version="1.0"?><html xmlns="http://www.w3.org/1999/xhtml"><body><doc><page width="600" height="800"><flow>{"".join(side)}</flow><flow>{"".join(main)}</flow></page></doc></body></html>'


class CvLayoutTests(unittest.TestCase):
    def build(self):
        pages = cv_layout.parse_bbox_layout(two_column_page(), [(600, 800)])
        return cv_layout.build_document(pages, sha256="a" * 64, file_name="x.pdf", kind="text-layer", engine="test", languages=["deu"], trigger="none", text_layer_chars=pages[0].text_chars, warnings=[])

    def test_two_columns_reading_order_and_kinds(self):
        document = self.build()
        page = document["pages"][0]
        self.assertEqual([c["role"] for c in page["columns"]], ["side", "main"])
        kinds = [(b["column"], b["kind"]) for b in page["blocks"]]
        self.assertEqual(kinds[:4], [("p1c1", "heading"), ("p1c1", "paragraph"), ("p1c1", "heading"), ("p1c1", "paragraph")])
        main = [b for b in page["blocks"] if b["column"] == "p1c2"]
        self.assertEqual(main[0]["kind"], "heading")
        # date and title on one visual row are merged into one date-line block
        self.assertEqual(main[1]["kind"], "date-line")
        self.assertEqual(main[1]["lines"], ["03/2024 - 03/2025 Beispiel GmbH - Entwicklung"])
        self.assertEqual(main[2]["kind"], "list-item")
        self.assertEqual([h["section"] for h in document["headings"]], ["skill", "language", "employment", "education"])
        ids = [b["id"] for b in page["blocks"]]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertEqual([b["order"] for b in page["blocks"]], list(range(len(ids))))

    def test_extraction_to_lines_joins_wraps_and_keeps_entries(self):
        document = self.build()
        lines, hints, blocks = extraction_to_lines(document)
        self.assertEqual(lines[0], "Kenntnisse")
        self.assertEqual(lines[1], "Java, Spring, Testautomatisierung")
        self.assertEqual(lines[2], "Sprachen")
        self.assertEqual(lines[3:5], ["Deutsch", "Englisch"])
        self.assertIn("• Backend mit Java.", lines)
        self.assertIn("09/1998 - 06/2001 Ausbildung bei der Firma Muster in Beispielstadt", lines)
        self.assertTrue(all(blocks[n].startswith("p1c") for n in blocks))
        education_line = lines.index("09/1998 - 06/2001 Ausbildung bei der Firma Muster in Beispielstadt") + 1
        self.assertEqual(hints[education_line]["institution"], "Firma Muster")
        self.assertEqual(hints[education_line]["location"], "Beispielstadt")

    def test_normalize_extraction_document_builds_records(self):
        document = self.build()
        proposal = normalize_extraction_document(document, media_type="application/pdf", byte_size=10)
        records = proposal["proposal"]
        self.assertEqual([r["company"] for r in records["experience"]], ["Beispiel GmbH"])
        self.assertEqual(records["experience"][0]["role"], "Entwicklung")
        self.assertEqual(records["experience"][0]["details"][0]["text"], "Backend mit Java.")
        self.assertEqual(records["education"][0]["institution"], "Firma Muster")
        self.assertEqual(records["education"][0]["location"], "Beispielstadt")
        self.assertEqual([s["name"] for s in records["skills"]], ["Java", "Spring", "Testautomatisierung"])
        self.assertEqual([l["language"] for l in records["languages"]], ["Deutsch", "Englisch"])
        self.assertEqual(len(proposal["extraction"]["block_manifest"]), proposal["extraction"]["line_count"])

    def test_tesseract_tsv_parsing(self):
        tsv = "\n".join([
            "level\tpage_num\tblock_num\tpar_num\tline_num\tword_num\tleft\ttop\twidth\theight\tconf\ttext",
            "1\t1\t0\t0\t0\t0\t0\t0\t600\t800\t-1\t",
            "5\t1\t1\t1\t1\t1\t30\t40\t60\t12\t96\tKenntnisse",
            "5\t1\t1\t2\t1\t1\t30\t60\t40\t10\t91\tJava,",
            "5\t1\t1\t2\t1\t2\t75\t60\t50\t10\t88\tSpring",
            "5\t1\t1\t2\t2\t1\t30\t74\t40\t10\t-1\t",
        ])
        page = cv_layout.parse_tesseract_tsv(tsv, 1, None)
        self.assertEqual((page.width, page.height), (600, 800))
        self.assertEqual(len(page.blocks), 2)
        self.assertEqual(page.blocks[1].lines[0].text, "Java, Spring")
        self.assertAlmostEqual(page.blocks[1].lines[0].conf, 0.895, places=3)

    def test_document_is_json_serialisable_and_bounded(self):
        document = self.build()
        text = json.dumps(document, ensure_ascii=False)
        self.assertIn('"contract": "cv-extraction"', text)
        self.assertLessEqual(len(document["pages"][0]["blocks"]), cv_layout.MAX_BLOCKS_PER_PAGE)


if __name__ == "__main__":
    unittest.main()
