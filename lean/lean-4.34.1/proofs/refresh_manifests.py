#!/usr/bin/env python3
"""Prepare exact replay manifests from the working sources and current Lake traces."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
from types import SimpleNamespace


verify = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("verify.py"))))
ROOT = verify.ROOT
REPO = ROOT.parents[1]
COMPILER = f"Lean {verify.LEAN_VERSION}, commit {verify.LEAN_COMMIT}"


def lane_sources(lane):
    sources = {}
    files = sorted((ROOT / "Response").rglob("*.lean"))
    files += sorted((ROOT / "proofs" / lane).glob("*.lean"))
    for file in files:
        path = file.relative_to(ROOT).as_posix()
        if path.startswith("Response/"):
            name = path[:-5].replace("/", ".")
        else:
            name = file.stem
        if not verify.DECLARATION.fullmatch(name) or name in sources:
            raise ValueError(f"Invalid or duplicate source module: {name}")
        sources[name] = path
    _, contents = verify.source_graph(verify.LANES[lane][0], sources, verify.project_bytes)
    return {name: (sources[name], raw) for name, raw in contents.items()}


def trace_for(library, name):
    base = library / Path(*name.split("."))
    file = base.with_suffix(".trace")
    if not file.is_file() or not base.with_suffix(".olean").is_file():
        return None
    trace = json.loads(file.read_text(encoding="utf-8"))
    if trace.get("synthetic") is not False or not trace.get("outputs", {}).get("o"):
        return None
    if not any(row[0] == COMPILER for row in trace["inputs"]):
        return None
    if any(entry["level"] == "error" for entry in trace["log"]):
        return None
    return trace


def lake_hashes(files):
    # Let Lake compute the source hash used in its traces. Git hashes below
    # separately pin the original bytes, including line endings.
    paths = "\n".join(file.as_posix() for file in files)
    literal = json.dumps(paths, ensure_ascii=False)
    source = (
        "import Lean\n"
        "import Lake.Build.Trace\n"
        "open Lean in\n"
        "run_cmd do\n"
        f"  let paths := ({literal} : String).splitOn \"\\n\"\n"
        "  for path in paths do\n"
        "    let digest ← Lake.computeTextFileHash ⟨path⟩\n"
        '    IO.println s!"{digest}"\n'
    )
    result = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--stdin"], cwd=ROOT,
        input=source.encode("utf-8"), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    output = result.stdout.decode("utf-8")
    if result.returncode:
        raise ValueError(f"Unable to hash the Lake source inputs:\n{output}")
    digests = output.splitlines()
    if len(digests) != len(files) or not all(len(digest) == 16 for digest in digests):
        raise ValueError("Lake did not return one source hash per file")
    return dict(zip(files, digests, strict=True))


def trace_matches(trace, file, digest):
    return any(label.endswith(".lean") and Path(label) == file and value == digest
               for label, value in trace["inputs"])


def compiled_warnings(path, raw):
    """Check an explicitly selected inherited source without changing Lake objects."""
    file = ROOT / path
    if verify.project_bytes(path) != raw:
        raise ValueError(f"Source changed before warning check: {path}")
    result = subprocess.run(
        ["lake", "env", "lean", "--threads=1", "--json", f"--root={ROOT}", str(file)],
        cwd=REPO, text=True, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise ValueError(f"Warning check could not compile {path}:\n{result.stdout}")
    if verify.project_bytes(path) != raw:
        raise ValueError(f"Source changed during warning check: {path}")
    warnings = []
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] == "warning":
            if (REPO / message["fileName"]).resolve() != file.resolve():
                raise ValueError(f"Unexpected warning source while compiling {path}: {message['fileName']}")
            warnings.append(message["data"])
    return warnings


def manifest_bytes(file, entries):
    previous = verify.read_manifest(file.read_bytes(), file.name)
    position = {path: index for index, path in enumerate(previous)}
    ordered = sorted(entries, key=lambda row: (position.get(row[0], len(position)), row[0]))
    return "".join(f"{verify.blob(raw)}\t{path}\n" for path, raw in ordered).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", metavar="lane",
                        help="choose among er, regular, zigzag and spin-glass (default: all)")
    parser.add_argument("--library", type=Path, default=REPO / ".lake/build/lib/lean",
                        help="Lean objects and Lake traces from a build of this checkout")
    parser.add_argument("--packages", type=Path, default=REPO / ".lake/packages",
                        help="package checkouts used by the Lake build")
    parser.add_argument("--compile-warning", action="append", default=[], metavar="RESPONSE_PATH",
                        help="compile this inherited project-relative path to verify its warnings")
    parser.add_argument("--write", action="store_true",
                        help="replace the selected manifests and print the required verifier pins")
    opts = parser.parse_args()
    papers = opts.papers or sorted(verify.LANES)
    if unknown := set(papers) - verify.LANES.keys():
        parser.error("Unknown replay lane: " + ", ".join(sorted(unknown)))
    if len(set(papers)) != len(papers):
        parser.error("Expected each lane at most once")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if f"version {verify.LEAN_VERSION}," not in version or f"commit {verify.LEAN_COMMIT}" not in version:
        parser.error(f"Expected {COMPILER}, found {version.strip()}")
    if verify.git(opts.packages.resolve() / "mathlib", "rev-parse", "HEAD").decode().strip() != verify.MATHLIB:
        parser.error(f"Expected Mathlib at {verify.MATHLIB}")

    lanes = {lane: lane_sources(lane) for lane in papers}
    direct = {}
    if opts.compile_warning:
        if opts.packages.resolve() != (REPO / ".lake/packages").resolve():
            parser.error("--compile-warning requires the root Lake package directory")
        root_version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=REPO, text=True)
        if f"version {verify.LEAN_VERSION}," not in root_version or f"commit {verify.LEAN_COMMIT}" not in root_version:
            parser.error(f"Expected the root Lake environment to use {COMPILER}")
        reachable = {path: raw for entries in lanes.values() for path, raw in entries.values()}
        for path in dict.fromkeys(opts.compile_warning):
            if not path.startswith("Response/") or path not in reachable:
                parser.error(f"Expected an inherited source in a selected lane: {path}")
            direct[path] = compiled_warnings(path, reachable[path])
            print(f"Compiled {path} directly, with {len(direct[path])} warnings")
    sources = {name: ROOT / path for entries in lanes.values() for name, (path, _) in entries.items()}
    library = opts.library.resolve()
    traces = {name: trace for name in sources if (trace := trace_for(library, name)) is not None}
    files = sorted({sources[name] for name in traces})
    digests = lake_hashes(files) if files else {}

    updated = {}
    for lane, entries in lanes.items():
        warnings = []
        strict_warnings = []
        unchecked = 0
        for name, (path, raw) in entries.items():
            trace = traces.get(name)
            file = sources[name]
            if path in direct:
                messages = direct[path]
            elif trace is None or not trace_matches(trace, file, digests[file]):
                unchecked += 1
                continue
            else:
                messages = [entry["message"] for entry in trace["log"] if entry["level"] == "warning"]
            if messages:
                if not path.startswith("Response/") or any("declaration uses `sorry`" in m for m in messages):
                    strict_warnings.append(path)
                else:
                    warnings.append((path, raw))
        print(f"{lane}: {len(entries)} reachable sources; {unchecked} lack matching compilation evidence")
        for path in sorted(strict_warnings):
            print(f"  remains strict despite a build warning: {path}")
        for filename, rows in (
            ("IMPORT-OBJECTS.tsv", entries.values()),
            ("UPSTREAM-WARNING-OBJECTS.tsv", warnings),
        ):
            file = ROOT / "proofs" / lane / filename
            raw = manifest_bytes(file, rows)
            print(f'  ["{filename}", "{verify.blob(raw)}", {len(rows)}]')
            updated[file] = raw

    if opts.write:
        for entries in lanes.values():
            for path, raw in entries.values():
                if verify.project_bytes(path) != raw:
                    raise ValueError(f"Source changed during refresh: {path}")
        for file, raw in updated.items():
            file.write_bytes(raw)
        print("Update the matching pins and counts in verify.py before running --plan-only.")
    else:
        print("No manifests written. Pass --write to apply these rows.")


if __name__ == "__main__":
    main()
