"""Check all tracked Lean sources, including files not selected by Lake."""
import argparse
from pathlib import Path
import re
import subprocess

def measure(raw: bytes) -> tuple[int, bool]:
    source = raw.decode("utf-8-sig")
    n = raw.count(b"\n") + int(bool(raw) and not raw.endswith(b"\n"))
    pos, depth = 0, 0
    while pos < len(source):
        if source.startswith("/-", pos):
            depth += 1
            pos += 2
        elif depth and source.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif depth or source[pos].isspace():
            pos += 1
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = len(source) if end < 0 else end + 1
        else:
            break
    return n, bool(re.match(r"module(?=[ \t]*(?:\r?\n|--|/-|\Z))", source[pos:]))

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    raw = subprocess.check_output(["git", "-C", str(root), "ls-files", "-z", "--", "*.lean"])
    paths = [Path(x.decode("utf-8")) for x in raw.split(b"\0") if x]
    missing = too_long = invalid = 0
    for rel in paths:
        p = root / rel
        try:
            if p.is_symlink() or not p.is_file():
                raise ValueError("not a regular source file")
            lines, is_module = measure(p.read_bytes())
        except (OSError, UnicodeError, ValueError) as exc:
            invalid += 1
            if args.list:
                print(f"{rel}: {exc}")
            continue
        if not is_module and rel.name != "lakefile.lean":
            missing += 1
            if args.list:
                print(f"{rel}: missing module header")
        if lines > 10_000:
            too_long += 1
            if args.list:
                print(f"{rel}: {lines} lines exceeds 10,000")
    print(f"{len(paths)} tracked Lean files, {missing} missing module headers, {too_long} over 10,000 lines, {invalid} invalid.")
    return int(bool(missing or too_long or invalid))

if __name__ == "__main__":
    raise SystemExit(main())
