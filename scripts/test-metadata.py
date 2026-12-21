"""Run with python3 -I scripts/test-metadata.py. No Lean installation required."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from metadata_checks import axiom_errors, check_people  # noqa: E402


class Credits(unittest.TestCase):
    def setUp(self):
        self.data = {
            "project": {"authors": ["wispiANt"], "responsible_maintainers": ["wispiANt"]},
            "automation": {"methods": [{"models": ["GPT-6.3 Astra", "Claude Opus 5.5"]},
                                       {"models": ["Another model"]}]},
            "review": {"reviewers": ["Claude Opus 5.5"]},
            "sources": [{"authors": ["Claude (Anthropic)"]}],
        }

    def test_roles_are_distinct(self):
        self.data["project"]["authors"].append({"name": "Claude Example"})
        check_people(self.data)

    def test_model_credit_as_only_author(self):
        self.data["project"]["authors"] = ["AI: GPT-6.3 Astra and Claude Opus 5.5."]
        with self.assertRaisesRegex(ValueError, "project.authors"):
            check_people(self.data)

    def test_mixed_and_structured_credits(self):
        for field in ("authors", "responsible_maintainers"):
            for model in ("  ai : a model", "GPT-6", "another  MODEL", "Claude Opus 5.5"):
                with self.subTest(field=field, model=model):
                    self.data["project"][field].append({"name": model})
                    with self.assertRaisesRegex(ValueError, "project." + field):
                        check_people(self.data)
                    self.data["project"][field].pop()

    def test_scalar_model_credit(self):
        self.data["automation"]["methods"] = [{"models": "Another Model"}]
        self.data["project"]["authors"] = ["another model"]
        with self.assertRaisesRegex(ValueError, "project.authors"):
            check_people(self.data)

    def test_singular_maintainer(self):
        del self.data["project"]["responsible_maintainers"]
        self.data["project"]["responsible_maintainer"] = "Another model"
        with self.assertRaisesRegex(ValueError, "responsible_maintainers"):
            check_people(self.data)


class Axioms(unittest.TestCase):
    def test_empty_claim_for_nonempty_proof(self):
        observed = {"Chet.conjecture437": {"axioms": ["propext", "Classical.choice", "Quot.sound"]}}
        self.assertIn("status.axioms", axiom_errors({"axioms": []}, observed)[0])

    def test_missing_declaration(self):
        observed = {"a": {"axioms": []}, "Missing.target": None}
        errors = axiom_errors({"axioms": []}, observed)
        self.assertEqual(len(errors), 1)
        self.assertIn("Missing.target: not declared", errors[0])

    def test_axiom_free(self):
        self.assertEqual([], axiom_errors({"axioms": []}, {"a": {"axioms": []}}))

    def test_overreport_and_malformed(self):
        for declared in (["Quot.sound"], "propext", None):
            self.assertTrue(axiom_errors({"axioms": declared}, {"a": {"axioms": []}}))

    def test_package_union_and_result_scope(self):
        observed = {"a": {"axioms": ["propext"]}, "b": {"axioms": ["Quot.sound"]}}
        both = ["Quot.sound", "propext"]
        status = {"axioms": both, "main_results": [
            {"declaration": ["a", "b"], "axioms": both},
            {"declaration": "b", "axioms": ["Quot.sound"]}]}
        self.assertEqual([], axiom_errors(status, observed))
        status["main_results"][1]["axioms"] = both
        self.assertIn("status.main_results[1]", axiom_errors(status, observed)[0])


if __name__ == "__main__":
    unittest.main()
