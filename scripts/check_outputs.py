#!/usr/bin/env python3
"""Check numerical table reproduction from the distributed synthetic bundle."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parents[1]
expected = json.loads((root / "checks/expected-tables.json").read_text())
for name, digest in expected.items():
    path = root / "paper/tables" / name
    if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Table differs or is missing: {name}; render the distributed bundle first.")
for name in ["target_rho.png", "homog03.pdf"]:
    path = root / "paper/figures" / name
    if not path.is_file() or not path.stat().st_size:
        raise SystemExit(f"Missing generated figure: {name}")
print("Both simulation tables match exactly; Figures 1 and 3 are present.")
