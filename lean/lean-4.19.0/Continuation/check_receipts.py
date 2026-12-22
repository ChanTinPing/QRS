"""Check a partial or complete continuation replay without starting a compiler."""
import argparse
import json
from pathlib import Path
import sys
import replay


def verify(objects):
    plan = replay.Closure()
    env = json.loads((objects / "environment.json").read_text(encoding="utf8"))
    if env["source_manifest"] != replay.sha_file(replay.HERE / "MODULES.tsv"):
        raise replay.ReplayError("changed manifest since recorded run")
    stamps = {}
    for name in plan.order:
        path = objects / ".stamps" / replay.module_path(name, ".json")
        if not path.is_file():
            continue
        _, source_path, source, imports = plan.local[name]
        missing = [d for d in imports if d in plan.local and d not in stamps]
        if missing:
            # A concurrent compiler can finish a dependency and then its child
            # after this pass has already visited the dependency. Try again.
            raise replay.ReplayError(f"missing receipt chain at {name} via {missing}")
        stamp = json.loads(path.read_text(encoding="utf8"))
        expected = replay.hash_json([env["external"], name, source,
            [(d, stamps[d]["fingerprint"] if d in plan.local else "public") for d in imports]])
        is_module, _ = replay.source_header(source_path.read_text(encoding="utf8"), source_path)
        artifacts = replay.artifact_hashes(objects / replay.module_path(name, ".olean"), is_module)
        required = {"schema": replay.SCHEMA, "fingerprint": expected,
                    "object_sha256": artifacts[".olean"], "artifacts": artifacts,
                    "source_sha256": source, "flags": replay.STRICT, "deps": imports}
        if not replay.valid_compiler(stamp) or any(stamp.get(k) != v for k, v in required.items()):
            raise replay.ReplayError(f"invalid receipt at {name}")
        stamps[name] = stamp
    return env, plan, stamps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objects", type=Path)
    parser.add_argument("--export", type=Path, help="write a path-free receipt table")
    args = parser.parse_args()
    env, plan, receipts = verify(args.objects)
    print(f"Verified object chains {len(receipts)}/{len(plan.order)}")
    print(f"Recorded public fingerprint {env['external']}")
    print("This checks local receipt bytes against the recorded public fingerprint."
          " Only replay.py rehashes public objects and runs the final declaration audit.")
    if args.export:
        fields = ("source_sha256", "fingerprint", "object_sha256")
        with args.export.open("x", encoding="utf8", newline="\n") as out:
            print("module", *fields, sep="\t", file=out)
            for name in plan.order:
                if name in receipts:
                    print(name, *(receipts[name][k] for k in fields), sep="\t", file=out)


if __name__ == "__main__":
    sys.setrecursionlimit(25000)
    main()
