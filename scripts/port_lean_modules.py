"""Plan conservative Lean module headers; never imply proof verification."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

HEADER = re.compile(rb"(?:prelude|(?:(?:public|private|meta)[ \t]+)*import[ \t]+[^ \t\r\n]+[^\r\n]*)(?=\r?\n|\Z)")

def skip(data: bytes, p: int) -> int:
    while p < len(data):
        if data[p:p+1] in b" \t\n\r":
            p += 1
        elif data.startswith(b"--", p):
            e = data.find(b"\n", p)
            p = len(data) if e < 0 else e + 1
        elif data.startswith(b"/-", p):
            p += 2
            d = 1
            while p < len(data) and d:
                if data.startswith(b"/-", p):
                    p += 2
                    d += 1
                elif data.startswith(b"-/", p):
                    p += 2
                    d -= 1
                else:
                    p += 1
            if d:
                raise ValueError("unterminated initial block comment")
        else:
            break
    return p

def port(data: bytes) -> bytes:
    data.decode("utf-8-sig")
    bom = 3 if data.startswith(b"\xef\xbb\xbf") else 0
    start = skip(data, bom)
    if re.match(rb"module\b", data[start:]):
        return data
    nl = b"\r\n" if b"\r\n" in data else b"\n"
    edits = []
    at = start
    end = None
    while m := HEADER.match(data, at):
        head = m[0]
        if head.startswith(b"import"):
            edits.append((at, at, b"public "))
        end = m.end()
        if data[end:end+2] == b"\r\n":
            end += 2
        elif data[end:end+1] == b"\n":
            end += 1
        at = skip(data, end)
    if re.match(rb"(?:(?:public|private|meta)[ \t]+)*import\b", data[at:]):
        raise ValueError("unrecognized import layout")
    prefix = b"module" + nl
    scope = b"@[expose] public section" + nl
    if end is None:
        # Insert before the original bytes, including any attached doc comment.
        return data[:bom] + prefix + nl + scope + nl + data[bom:]
    if end == len(data) and not data.endswith(b"\n"):
        scope = nl + scope
    edits.insert(0, (bom, bom, prefix + nl))
    edits.append((end, end, scope))
    for a, b, replacement in reversed(edits):
        data = data[:a] + replacement + data[b:]
    return data

def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--manifest", type=Path)
    args = ap.parse_args()
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    names = subprocess.check_output(["git", "-C", str(root), "ls-files", "-z", "--", "*.lean"])
    planned = []
    problems = []
    for item in names.split(b"\0"):
        if not item:
            continue
        rel = Path(item.decode("utf-8"))
        p = root / rel
        if rel.name == "lakefile.lean":
            continue
        try:
            if p.is_symlink() or not p.is_file():
                raise ValueError("not a regular source")
            old = p.read_bytes()
            new = port(old)
            if new.count(b"\n") + int(bool(new) and not new.endswith(b"\n")) > 10_000:
                raise ValueError("requires file splitting before conversion")
            if new != old:
                planned.append((p, old, new))
        except (OSError, UnicodeError, ValueError) as exc:
            problems.append((str(rel), str(exc)))
    for n,msg in problems:
        print(f"{n}: {msg}")
    print(f"{len(planned)} exact header candidates; {len(problems)} blocked files.")
    if problems:
        raise SystemExit(1)
    sha = lambda b: hashlib.sha256(b).hexdigest()
    if args.manifest:
        args.manifest.write_text(json.dumps([{"path": str(p.relative_to(root)), "before": sha(old), "after": sha(new)}
                                           for p,old,new in planned],indent=2)+"\n",encoding="utf-8")
    if args.apply:
        # Detect concurrent worktree changes before writing any source.
        assert all(p.read_bytes() == old for p,old,_ in planned)
        for p,_,new in planned:
            p.write_bytes(new)

if __name__ == "__main__":
    main()
