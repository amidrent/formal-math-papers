"""Repeat the selection experiments in two Python modes.

Run from the paper directory with Python 3.12 and the pinned requirements.
Historical timings and the unrelated pre-study calibration are excluded.
"""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RECEIPTS = ROOT / "receipts"
ENV = {
    **os.environ,
    "OPENBLAS_NUM_THREADS": "1",
    "OMP_NUM_THREADS": "1",
    "PYTHONHASHSEED": "0",
}
ENV.pop("PYTHONOPTIMIZE", None)


def execute(flags: tuple[str, ...], module: str, *args: str | Path) -> bytes:
    print("Running", *flags, module, flush=True)
    return subprocess.check_output([sys.executable, *flags, "-m", module, *args], cwd=ROOT, env=ENV)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def compare(label: str, data: bytes, expected: str):
    if not data.strip() or sha(data) != expected:
        raise ValueError(f"{label} mismatch. Got {sha(data)}, expected {expected}.")


def main():
    modes = json.loads((RECEIPTS / "modes.json").read_text())["mode_digests_excluding_timing"]
    outputs = {}
    for flags in (("-B",), ("-B", "-O")):
        tag = " ".join(flags)
        with tempfile.TemporaryDirectory() as temp:
            results = Path(temp) / "falsification.json"
            csv = Path(temp) / "benchmark.csv"
            execute(
                flags, "opr14.falsify_opr14", "--scipy", "--output", results, "--csv", csv
            )
            data = {p.name: p.read_bytes() for p in (results, csv)}
            for label in ("boundaries", "policy_gap", "scaling", "sharpness"):
                data[label + ".json"] = execute(flags, f"opr14.{label}")
            for label in ("widths", "relaxation", "polytopes"):
                data[label + ".json"] = execute(flags, f"opr14.check_{label}")
            for name, raw in data.items():
                compare(name, raw, sha((RECEIPTS / name).read_bytes()))
                compare(name, raw, outputs.setdefault(name, sha(raw)))
            for key, name in (
                ("stress", "falsification.json"),
                ("benchmark", "benchmark.csv"),
                ("boundaries", "boundaries.json"),
            ):
                compare(key, data[name], modes[key][tag])
    print(json.dumps(outputs, sort_keys=True, indent=2))
    print("All witnesses and results agree in both modes.")


if __name__ == "__main__":
    main()
