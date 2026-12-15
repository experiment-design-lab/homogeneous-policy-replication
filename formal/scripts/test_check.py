"""Regression checks for the verification report, not substitutes for Lean proofs."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check


class AuditTests(unittest.TestCase):
    def output(self, axiom="propext, Classical.choice, Quot.sound"):
        return "\n".join(
            f"'HomogeneousPolicy.{name}' depends on axioms: [{axiom}]"
            for name in sorted(check.EXPECTED_THEOREMS)
        )

    def test_complete_standard_audit(self):
        self.assertEqual(len(check.parse_axioms(self.output())), len(check.EXPECTED_THEOREMS))

    def test_multiline_axioms(self):
        self.assertEqual(len(check.parse_axioms(self.output("propext,\n Classical.choice"))), len(check.EXPECTED_THEOREMS))

    def test_axiom_free_results(self):
        output = "\n".join(
            f"'HomogeneousPolicy.{name}' does not depend on any axioms"
            for name in check.EXPECTED_THEOREMS
        )
        self.assertTrue(all(not axioms for axioms in check.parse_axioms(output).values()))

    def test_unfinished_or_custom_axiom_fails(self):
        for axiom in ("sorryAx", "customAxiom", "Lean.ofReduceBool"):
            with self.subTest(axiom=axiom), self.assertRaises(ValueError):
                check.parse_axioms(self.output(axiom))

    def test_missing_or_unexpected_result_fails(self):
        for output in ("", self.output().split("\n", 1)[1],
                       self.output() + "\n'Other.result' depends on axioms: []"):
            with self.subTest(output=output), self.assertRaises(ValueError):
                check.parse_axioms(output)

    def test_duplicate_result_fails(self):
        with self.assertRaises(ValueError):
            check.parse_axioms(self.output() + "\n" + self.output())

    def test_wrong_compiler_fails(self):
        toolchain = "leanprover/lean4:v4.36.0\n"
        check.validate_version("Lean (version 4.36.0, platform)", toolchain)
        with self.assertRaises(ValueError):
            check.validate_version("Lean (version 4.35.0, platform)", toolchain)

    def concrete_types(self):
        return "\n".join(f"@HomogeneousPolicy.{name} : True"
                         for name in sorted(check.EXPECTED_THEOREMS)
                         if name.startswith("concrete_"))

    def test_complete_concrete_type_audit(self):
        check.validate_concrete_types(self.concrete_types())

    def test_concrete_type_regressions_fail(self):
        outputs = ("", self.concrete_types() + "\n" + self.concrete_types(),
                   self.concrete_types() + "\n(hZ : HasDirichletNormalization ν p)")
        for output in outputs:
            with self.subTest(output=output), self.assertRaises(ValueError):
                check.validate_concrete_types(output)

    def test_failed_run_replaces_previous_success(self):
        with tempfile.TemporaryDirectory() as directory:
            checks = Path(directory)
            report = checks / "verification.json"
            report.write_text('{"status": "checked_first_milestone"}', encoding="utf-8")
            with patch.object(check, "CHECKS", checks), \
                    patch.object(check, "verify", side_effect=RuntimeError("build failed")), \
                    patch("sys.stderr"):
                self.assertEqual(check.main(), 1)
            self.assertEqual(json.loads(report.read_text(encoding="utf-8"))["status"], "failed")
            self.assertFalse((checks / "verification.json.tmp").exists())


if __name__ == "__main__":
    unittest.main()
