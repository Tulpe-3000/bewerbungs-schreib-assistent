from __future__ import annotations

import copy
import unittest

from scripts.cv_import_contract import (
    ImportContractError,
    materialize_ai_structure_request,
    prune_ai_structure_request,
    validate_ai_structure_request,
)
from tests.test_cv_import_contract import (
    FIXTURES,
    ai_materialization_request,
    ai_validation_request,
    complex_ai_proposal,
    extract_cv,
)


def _unbacked(field: dict) -> dict:
    """A value the source does not contain verbatim (paraphrased by the model)."""
    changed = copy.deepcopy(field)
    changed["value"] = changed["value"] + " (umformuliert)"
    changed["source_anchor"]["quote"] = changed["value"]
    return changed


class AiPruningTests(unittest.TestCase):
    def setUp(self) -> None:
        self.base = extract_cv(FIXTURES / "synthetic-complex-german-cv.html")
        self.provider = complex_ai_proposal(self.base)

    def prune(self, provider: dict) -> dict:
        return prune_ai_structure_request(ai_validation_request(self.base, provider))

    def test_backed_proposal_passes_unchanged(self) -> None:
        result = self.prune(self.provider)
        self.assertEqual(result["discarded"], [])
        self.assertEqual(result["ai_proposal"], self.provider)

    def test_strict_validator_still_rejects_the_unpruned_answer(self) -> None:
        provider = copy.deepcopy(self.provider)
        provider["employment"][0]["role"] = _unbacked(provider["employment"][0]["role"])
        with self.assertRaises(ImportContractError) as raised:
            validate_ai_structure_request(ai_validation_request(self.base, provider))
        self.assertEqual(raised.exception.code, "out_of_source_value")

    def test_unbacked_scalar_becomes_an_open_question_and_the_rest_validates(self) -> None:
        provider = copy.deepcopy(self.provider)
        provider["employment"][0]["role"] = _unbacked(provider["employment"][0]["role"])
        result = self.prune(provider)
        self.assertEqual(result["discarded"], ["ai_proposal.employment[0].role"])
        role = result["ai_proposal"]["employment"][0]["role"]
        self.assertIsNone(role["value"])
        self.assertIsNone(role["source_anchor"])
        self.assertEqual(role["confidence"], 0)
        self.assertTrue(role["questions"])
        validated = validate_ai_structure_request(ai_validation_request(self.base, result["ai_proposal"]))
        values = {item["path"]: item["value"] for item in validated["suggestions"]}
        self.assertIsNone(values["employment[0].role"])
        self.assertEqual(values["employment[0].employer"], "Beispiel Systeme GmbH")
        materialize_ai_structure_request(ai_materialization_request(self.base, result["ai_proposal"]))

    def test_unbacked_list_item_skill_and_alternative_are_removed(self) -> None:
        provider = copy.deepcopy(self.provider)
        provider["projects"][0]["technologies"][1] = _unbacked(provider["projects"][0]["technologies"][1])
        provider["skills"][0] = _unbacked(provider["skills"][0])
        role = provider["employment"][0]["role"]
        role["alternatives"][0] = _unbacked(role["alternatives"][0])
        result = self.prune(provider)
        self.assertEqual(len(result["discarded"]), 3)
        pruned = result["ai_proposal"]
        self.assertEqual([item["value"] for item in pruned["projects"][0]["technologies"]], ["TypeScript"])
        self.assertEqual([item["value"] for item in pruned["skills"]], ["PostgreSQL"])
        self.assertEqual(pruned["employment"][0]["role"]["alternatives"], [])
        validate_ai_structure_request(ai_validation_request(self.base, pruned))

    def test_record_without_any_backed_value_is_dropped(self) -> None:
        provider = copy.deepcopy(self.provider)
        language = provider["languages"][1]
        language["language"] = _unbacked(language["language"])
        language["level"] = _unbacked(language["level"])
        result = self.prune(provider)
        self.assertEqual(len(result["ai_proposal"]["languages"]), 1)
        validate_ai_structure_request(ai_validation_request(self.base, result["ai_proposal"]))

    def test_structural_defects_are_not_hidden_by_pruning(self) -> None:
        provider = copy.deepcopy(self.provider)
        provider["employment"][0]["role"]["status"] = "verified"
        result = self.prune(provider)
        self.assertEqual(result["discarded"], [])
        with self.assertRaises(ImportContractError):
            validate_ai_structure_request(ai_validation_request(self.base, result["ai_proposal"]))


if __name__ == "__main__":
    unittest.main()
