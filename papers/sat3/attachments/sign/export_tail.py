"""Export literal arm atoms and rational prior upper grid for the Lean tail replay."""
from contextlib import redirect_stdout
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "planting"))
from verify_integer_matrix import armraw, table

if __name__ == "__main__":
    with redirect_stdout(sys.stderr):
        _, high = table()
    print(*(x for atom in armraw for x in atom), *high, sep="\n")
