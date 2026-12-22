#!/usr/bin/env python3
"""Write a Lean fixture for row 79 directly from the pinned .361 matrix."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import tempfile

import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="verify the committed Lean row")
    mode.add_argument("--output", type=Path, help="write the row to a new file")
    args = parser.parse_args()
    sat3 = Path(__file__).resolve().parents[2]
    matrix_payload = runpy.run_path(str(sat3 / "prepare.py"))["matrix_payload"]

    with tempfile.TemporaryDirectory() as work:
        payload = Path(work) / "payload"
        matrix_payload(payload)
        metadata = json.loads((payload / "input.json").read_text(encoding="utf-8"))
        with gzip.open(payload / "matrix.npy.gz", "rb") as source:
            matrix = np.load(source, allow_pickle=False)
    if matrix.shape != (2496, 2496) or matrix.dtype != np.dtype("<i8"):
        raise SystemExit("unexpected SAT matrix shape or data type")
    if hashlib.sha256(matrix.tobytes(order="C")).hexdigest() != metadata["sha256_int64"]:
        raise SystemExit("uncompressed SAT matrix hash mismatch")

    row = matrix[79].tolist()
    lines = [
        ", ".join(str(x) for x in row[start:start + 10])
        for start in range(0, len(row), 10)
    ]
    fixture = (
        "module\n\n"
        "/-! Row 79 (zero-based) of the original integer matrix. Verify with\n"
        "    generate_row79.py --check independently of NorthBlock2. -/\n"
        "set_option maxRecDepth 80000\n\n"
        "@[expose] public def RowFixture.row : List Int := [\n  "
        + ",\n  ".join(lines)
        + "\n]\n"
    )
    if args.check:
        source = Path(__file__).with_name("NorthRow79Fixture.lean")
        if source.is_symlink() or source.read_bytes() != fixture.encode("utf-8"):
            raise SystemExit("original matrix and Lean row 79 fixture disagree")
        print(f"Verified all {len(row)} coordinates in row 79 of the original matrix.")
    else:
        with args.output.open("x", encoding="utf-8", newline="\n") as out:
            out.write(fixture)


if __name__ == "__main__":
    main()
