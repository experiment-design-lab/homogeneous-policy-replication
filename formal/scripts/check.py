#!/usr/bin/env python3
"""Build the companion and audit transitive axioms of the main results."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
LAKE = ROOT / "scripts/lake"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = {
    name
    for path in sorted((ROOT / "HomogeneousPolicy").glob("*.lean"))
    for name in re.findall(r"^(?:theorem|lemma)\s+(\w+)", path.read_text(encoding="utf-8"), re.M)
}
SUCCESS_STATUS = "checked_core_extension"


def run(args, log):
    result = subprocess.run([str(LAKE), *args], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (CHECKS / log).write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"Lake command failed ({result.returncode}); see {CHECKS / log}\n"
                           + result.stdout)
    return result.stdout


def parse_axioms(output):
    """Reject missing, duplicate, unexpected, or nonstandard axiom dependencies."""
    audited = {}

    def record(name, axioms):
        if name in audited:
            raise ValueError(f"Duplicate audit entry: {name}")
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(unexpected)}")
        audited[name] = sorted(axioms)

    for name, axiom_text in re.findall(
            r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.M):
        axioms = [a.strip() for a in axiom_text.split(",") if a.strip()]
        record(name, axioms)
    for name in re.findall(r"^'([^']+)' does not depend on any axioms", output, re.M):
        record(name, [])
    expected = {"HomogeneousPolicy." + name for name in EXPECTED_THEOREMS}
    if set(audited) != expected:
        raise ValueError(f"Axiom audit mismatch: missing {sorted(expected - set(audited))}; "
                         f"unexpected {sorted(set(audited) - expected)}")
    return dict(sorted(audited.items()))


def validate_version(version, toolchain):
    expected = toolchain.strip().removeprefix("leanprover/lean4:v")
    match = re.search(r"Lean \(version ([^,]+),", version)
    if not match or match.group(1) != expected:
        raise ValueError(f"Compiler does not match {toolchain.strip()}: {version}")


def validate_concrete_types(output):
    expected = {"HomogeneousPolicy." + name for name in EXPECTED_THEOREMS
                if name.startswith("concrete_")}
    checked = re.findall(r"^@?(HomogeneousPolicy\.concrete_\w+)\s*:", output, re.M)
    if set(checked) != expected or len(checked) != len(expected):
        raise ValueError("Concrete Dirichlet theorem-type audit is incomplete or duplicated.")
    if "HasDirichletNormalization" in output:
        raise ValueError("A concrete Dirichlet theorem still exposes a normalization hypothesis.")


def validate_dependencies(manifest):
    """Check actual dependency checkouts against the committed lockfile."""
    revisions = {}
    for package in manifest["packages"]:
        if package["type"] != "git":
            raise ValueError(f"Unpinned dependency: {package['name']}")
        checkout = ROOT / manifest["packagesDir"] / package["name"]
        actual = subprocess.run(["git", "rev-parse", "HEAD"], cwd=checkout,
                                check=True, capture_output=True, text=True).stdout.strip()
        if actual != package["rev"]:
            raise ValueError(f"Dependency revision mismatch: {package['name']}")
        dirty = subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=checkout)
        if dirty.returncode:
            raise ValueError(f"Dependency has modified tracked files: {package['name']}")
        revisions[package["name"]] = actual
    return dict(sorted(revisions.items()))


def write_report(report):
    """Replace the report atomically so a failed run cannot leave a stale success."""
    temporary = CHECKS / "verification.json.tmp"
    temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    temporary.replace(CHECKS / "verification.json")


def source_hashes():
    sources = [ROOT / "HomogeneousPolicy.lean",
               *sorted((ROOT / "HomogeneousPolicy").glob("*.lean")),
               ROOT / "lakefile.toml", ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
               ROOT / ".gitignore", *sorted(ROOT.glob("*.md")),
               *(p for p in sorted((ROOT / "scripts").iterdir()) if p.is_file())]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sources}


def verify():
    checked_sources = source_hashes()
    manifest_path = ROOT / "lake-manifest.json"
    locked_manifest = manifest_path.read_bytes()
    manifest = json.loads(locked_manifest)
    version = run(["env", "lean", "--version"], "lean-version.log").strip()
    validate_version(version, (ROOT / "lean-toolchain").read_text(encoding="utf-8"))
    revisions = validate_dependencies(manifest)
    print("Building the pinned Lean companion...", flush=True)
    run(["build"], "build.log")
    print("Auditing transitive axioms...", flush=True)
    output = run(["env", "lean", "-DwarningAsError=true",
                  "HomogeneousPolicy/AxiomAudit.lean"], "axioms.log")
    audited = parse_axioms(output)
    print("Checking concrete Dirichlet theorem hypotheses...", flush=True)
    normalization_types = run(["env", "lean", "-DwarningAsError=true",
                               "HomogeneousPolicy/NormalizationAudit.lean"], "normalization-types.log")
    validate_concrete_types(normalization_types)
    if manifest_path.read_bytes() != locked_manifest:
        raise ValueError("Lake changed lake-manifest.json during verification.")
    if source_hashes() != checked_sources:
        raise ValueError("Companion sources changed during verification.")
    report = {
        "schema_version": 1,
        "status": SUCCESS_STATUS,
        "lean_version": version,
        "mathlib_revision": revisions["mathlib"],
        "dependency_revisions": revisions,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "audited_theorems": audited,
        "source_sha256": checked_sources,
        "scope": {
            "conditional_on_sample_proposition_1": "proved for uniform slot permutations",
            "positive_unit_denominators": "proved under nonempty units and positive arm slots",
            "bias_formula_algebra": "proved for supplied balanced moment functions",
            "superpopulation_expectation": "proved under integrability and identical cluster contrast laws",
            "dirichlet_moment_derivation": "proved for the concrete Dirichlet law without a normalization hypothesis",
            "dirichlet_normalizing_integral": "proved by Beta-integral induction and transport to coordinate Lebesgue measure",
            "simplex_reference_measure": "chart pushforward proved equal to Lebesgue measure restricted to the open coordinate simplex",
            "concrete_dirichlet_theorem_types": "checked; no HasDirichletNormalization hypothesis",
            "finite_library_exposure_moments": "proved from product categorical assignment masses and deployment weights",
            "dm_probability_limit": "proved from the cluster strong law and positive mean counts",
            "linear_mean_limit": "proved from integrable unit moments and zero selected residual moments",
            "empty_arm_conditioning": "empty probability vanishes; conditioning on events with probability tending to one preserves consistency",
        },
    }
    write_report(report)
    print(f"Verified {len(audited)} main results; only standard logical axioms occur.")


def main():
    CHECKS.mkdir(exist_ok=True)
    write_report({"status": "running"})
    try:
        verify()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        write_report({"status": "failed", "error": str(error)})
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
