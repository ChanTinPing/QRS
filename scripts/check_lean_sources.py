"""Check all tracked Lean sources, including files not selected by Lake."""
import argparse
from pathlib import Path, PurePosixPath
import re
import subprocess

def measure(raw: bytes) -> tuple[int, bool]:
    source = raw.decode("utf-8")
    n = raw.count(b"\n") + int(bool(raw) and not raw.endswith(b"\n"))
    pos, depth = 0, 0
    while pos < len(source):
        if source.startswith("/-", pos):
            if depth == 0 and source.startswith(("/-!", "/--"), pos):
                return n, False
            if not depth:
                # Lean consumes the next character of an ordinary comment
                # before looking for a nested opener or a closer.
                pos += 1
            depth += 1
            pos += 2
        elif depth and source.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif depth or source[pos] in " \r\n":
            pos += 1
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = len(source) if end < 0 else end + 1
        else:
            break
    return n, bool(re.match(r"module(?= |\r?\n|--|/-|\Z)", source[pos:]))

ARTIFACTS = {".olean", ".ilean", ".ir", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}


def is_artifact(path: PurePosixPath) -> bool:
    return path.suffix.lower() in ARTIFACTS or path.name.lower().endswith((".olean.private", ".olean.server"))


def lfs_paths(root: Path, sha: str, names: list[bytes]):
    """Read attributes from the specified tree, even when the index has changed."""
    if not names:
        return
    git = ["git", "-C", str(root)]
    stdin = b"\0".join(names) + b"\0"

    def attributes(source):
        cmd = [*git, "check-attr", source, "-z", "filter", "--stdin"]
        return subprocess.run(cmd, input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    attrs = attributes(f"--source={sha}")
    if attrs.returncode == 129:
        # Older Git can use the index when it represents the requested tree.
        if subprocess.call([*git, "diff", "--cached", "--quiet", sha, "--"]):
            raise RuntimeError("Use Git with check-attr --source to check a revision other than the index")
        attrs = attributes("--cached")
    attrs.check_returncode()
    fields = attrs.stdout.split(b"\0")
    if len(fields) != 3 * len(names) + 1 or fields[-1]:
        raise RuntimeError("Incomplete git check-attr output")
    for i, name in enumerate(names):
        path, attr, value = fields[3 * i:3 * i + 3]
        if path != name or attr != b"filter":
            raise RuntimeError("Unexpected git check-attr record")
        if value == b"lfs":
            yield path.decode("utf-8")


def check_ref(root: Path, ref: str, show: bool, *, stats: dict | None = None) -> int:
    def call(*args: str) -> bytes:
        return subprocess.check_output(["git", "-C", str(root), *args])
    sha = call("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    entries = call("ls-tree", "-r", "-l", "-z", sha).split(b"\0")
    size = count = errors = max_lines = 0
    def error(msg: str) -> None:
        nonlocal errors
        errors += 1
        if show:
            print(msg)
    for path in lfs_paths(root, sha, [row.split(b"\t", 1)[1] for row in entries if row]):
        error(f"{path}: Git LFS filter")
    with subprocess.Popen(["git", "-C", str(root), "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as blobs:
        assert blobs.stdin is not None and blobs.stdout is not None
        for row in filter(None, entries):
            metadata, name = row.split(b"\t", 1)
            mode, typ, obj, length = metadata.split()
            rel = PurePosixPath(name.decode("utf-8"))
            if mode == b"160000":
                error(f"{rel}: Git submodule")
                continue
            if mode == b"120000":
                if rel.suffix == ".lean":
                    error(f"{rel}: symlinked Lean source")
                continue
            if typ != b"blob":
                error(f"{rel}: not a regular Git blob")
                continue
            n = int(length)
            size += n
            ignored = any(p in {".git", ".lake"} for p in rel.parts)
            if is_artifact(rel) and not ignored:
                error(f"{rel}: checked-in compiled artifact")
            is_lean = rel.suffix == ".lean" and not ignored
            if not is_lean and n > 4096:
                continue
            blobs.stdin.write(obj + b"\n")
            blobs.stdin.flush()
            header = blobs.stdout.readline().split()
            if header != [obj, b"blob", length]:
                raise RuntimeError(f"Unexpected git cat-file header for {rel}")
            data = blobs.stdout.read(n)
            if len(data) != n or blobs.stdout.read(1) != b"\n":
                raise RuntimeError(f"Truncated git blob for {rel}")
            if data.startswith((b"version https://git-lfs.github.com/spec/v1\n", b"version https://git-lfs.github.com/spec/v1\r\n")):
                error(f"{rel}: Git LFS pointer")
            if is_lean:
                count += 1
                try:
                    lines, is_module = measure(data)
                except UnicodeDecodeError:
                    error(f"{rel}: not UTF-8")
                    continue
                max_lines = max(max_lines, lines)
                if lines > 10_000:
                    error(f"{rel}: {lines} physical lines")
                if not is_module and rel.name != "lakefile.lean":
                    error(f"{rel}: missing module header or module doc before header")
        blobs.stdin.close()
    if blobs.returncode != 0:
        raise RuntimeError("git cat-file failed")
    if size > 500 * 1024**2:
        error(f"{size} bytes exceeds the 500 MiB source limit")
    if stats is not None:
        stats.update(lean_files=count, tracked_bytes=size, longest_lean_file_lines=max_lines, violations=errors)
    print(f"{sha}: {count} Lean files, {size} tracked regular-file bytes, {errors} violations.")
    return int(bool(errors))

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--ref", help="check committed Git blobs rather than tracked working-tree files")
    args = parser.parse_args()
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    if args.ref:
        return check_ref(root, args.ref, args.list)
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
