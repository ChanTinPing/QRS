"""Check copied moment boxes against the transcript of verify_transverse.py."""
import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
COPIES = [
    "derivative/verify_null.py",
    "estimates/verify_rows.py",
    "planting/verify_null_arm.py",
    "sign/verify_null.py",
    "sign/verify_moving.py",
    "sign/verify_poles.py",
]


def table(path, name):
    module = ast.parse((ROOT / path).read_text(encoding="utf-8"))
    for node in module.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
            if isinstance(target, ast.Name) and target.id.lower() == name:
                return [tuple(row) for row in ast.literal_eval(node.value)]
    raise ValueError(f"{path} has no {name} table")


def verify(lines):
    records = [ast.literal_eval(line) for line in lines if line.strip().startswith("[(1,")]
    if len(records) != 1:
        raise ValueError("Expected a single table from verify_transverse.py")
    box = {j: (lo, hi) for j, lo, hi in records[0]}
    if len(records[0]) != 72 or len(box) != 72 or any(lo > hi for lo, hi in box.values()):
        raise ValueError("Expected 72 distinct ordered intervals")
    for path in COPIES:
        rows = table(path, "raw")
        if len(set(j for j, _, _ in rows)) != len(rows) or not rows:
            raise ValueError(f"{path} has empty or duplicate orders")
        for j, lo, hi in rows:
            a, b = box[j]
            if not lo <= a <= b <= hi:
                raise ValueError(f"{path} misses part of moment {j}")
        print(path, len(rows), "enclosures")
    if table(COPIES[2], "armraw") != table(COPIES[-1], "armraw"):
        raise ValueError("The two copies of the discrete arm law differ")
    print("Discrete arm tables agree")


if __name__ == "__main__":
    verify(sys.stdin)
