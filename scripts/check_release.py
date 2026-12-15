#!/usr/bin/env python3
"""Check the public allowlist, immutable source hashes, and data boundary."""
from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parents[1]
allowed = set((root / "PUBLIC_FILES.txt").read_text().splitlines())
missing = sorted(name for name in allowed if not (root / name).is_file())
if missing:
    raise SystemExit(f"Missing release files: {missing}")
# Check every visible file in data/, even if Git ignores it.
actual_data = {str(path.relative_to(root)) for path in (root / "data").rglob("*") if path.is_file()}
if actual_data != {"data/README.md", "data/homogeneous_sims_v2.rds"}:
    raise SystemExit("Unexpected data files; distribute only the synthetic simulation bundle.")
result = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
                        cwd=root, check=True, capture_output=True)
visible = {name for name in result.stdout.decode().split("\0") if name}
if visible != allowed:
    raise SystemExit(f"Git file allowlist mismatch: extra={sorted(visible - allowed)}, missing={sorted(allowed - visible)}")
for name in allowed:
    if (root / name).is_symlink():
        raise SystemExit(f"Release file must not be a symbolic link: {name}")
manifest = json.loads((root / "release-manifest.json").read_text())
for name, digest in manifest["source_sha256"].items():
    if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source checksum changed: {name}; review and update the release manifest.")
print(f"Checked {len(allowed)} public files; only the synthetic bundle is distributed as data.")
