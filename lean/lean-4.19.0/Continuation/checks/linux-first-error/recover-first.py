#!/usr/bin/env python3
"""Select/verify the original transitive imports of the first missing JSP module."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import shutil
import sys

ROOT = "TrueFourCycleIndependentOffFreshEnrolledEndpointsAncestry"
BASE = Path(__file__).resolve().parent
INTAKE = BASE / "intake" / "TriangleRemoval" / "Continuation"
CANDIDATE = BASE / "first-error" / "TriangleRemoval" / "Continuation"
sys.path.insert(0, str(INTAKE))
import replay
import check_receipts

def load_table(path):
    with path.open(encoding="utf8", newline="") as inp:
        r = csv.DictReader(inp, delimiter="\t")
        return {row["module"]: row for row in r}, r.fieldnames

def source_root(continuation, row):
    return continuation / "Sources" if row["provider"] == "continuation" else continuation.parent / "Sources"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def collect(root):
    rows, fields = load_table(INTAKE / "MODULES.tsv")
    windows, _ = load_table(INTAKE / "checks" / "verified.tsv")
    visited, missing, public, order, active = {}, set(), set(), [], set()
    def rec(name):
        if name in active:
            raise SystemExit(f"unexpected dependency cycle at {name}")
        if name in visited or name in missing or name in public:
            return
        if name not in rows:
            if name.split(".")[0] not in {"Lean", "Mathlib", "Init", "Batteries", "Aesop", "Qq", "ProofWidgets", "Std"}:
                raise SystemExit(f"unknown public/private source: {name}")
            public.add(name)
            return
        row = rows[name]
        path = source_root(INTAKE, row) / replay.module_path(name, ".lean")
        if not path.is_file():
            missing.add(name)
            return
        raw = path.read_bytes()
        assert (sha(raw), blob(raw)) == (row["sha256"], row["git_blob"]), path.name
        active.add(name)
        for imp in replay.imports(raw.decode("utf8"), path):
            rec(imp)
        active.remove(name)
        visited[name] = (row.copy(), raw)
        order.append(name)
    rec(root)
    print(json.dumps({
        "root": root,
        "source_manifest_sha256": sha((INTAKE / "MODULES.tsv").read_bytes()),
        "approved_sources_read": len(visited),
        "known_unfetched_source_frontier": len(missing),
        "known_min_module_count": len(visited) + len(missing),
        "matched_windows_export_rows_not_imported": sum(windows.get(m, {}).get("source_sha256") == row["sha256"] for m, (row, _) in visited.items()),
        "public_direct_imports_resolved_so_far": len(public),
    }, indent=2))
    return visited, fields, missing, public

def configure(tmp):
    replay.HERE = tmp
    replay.ROOT = ROOT

def stage(visited, fields):
    old = b"      apply mem_insert_of_mem\n"
    new = b"      apply Finset.mem_insert_of_mem\n"
    row, raw = visited[ROOT]
    assert raw.count(old) == 1
    after = raw.replace(old, new)
    old_sha = row["sha256"]
    assert replay.imports(raw.decode("utf8"), ROOT) == replay.imports(after.decode("utf8"), ROOT)
    row["sha256"], row["git_blob"], row["stage"] = sha(after), blob(after), "strict-repair"
    visited[ROOT] = (row, after)
    for m, (row_m, raw_m) in visited.items():
        dest = source_root(CANDIDATE, row_m) / replay.module_path(m, ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if m == ROOT:
            dest.write_bytes(raw_m)
        elif dest.exists():
            assert sha(dest.read_bytes()) == row_m["sha256"], m
        else:
            shutil.copyfile(source_root(INTAKE, row_m) / replay.module_path(m, ".lean"), dest)
    with (CANDIDATE / "MODULES.tsv").open("w", encoding="utf8", newline="") as out:
        w = csv.DictWriter(out, fieldnames=fields, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(row_m for _, (row_m, _) in sorted(visited.items()))
    (CANDIDATE / "CANDIDATE.tsv").write_text(
        "module\tbefore_sha256\tafter_sha256\tchange\n"
        + f"{ROOT}\t{old_sha}\t{row['sha256']}\tQualify the Finset insertion lemma; no statement or import changes.\n"
    )
    configure(CANDIDATE)
    return replay.Closure()

def verify_windows_export(visited):
    windows, _ = load_table(INTAKE / "checks" / "verified.tsv")
    external = json.loads((INTAKE / "checks" / "environment.json").read_text())["external"]
    faithful = {}
    unavailable = set()
    for n, (source, raw) in visited.items():
        row = windows.get(n)
        if not row:
            unavailable.add(n)
            continue
        imports = replay.imports(raw.decode("utf8"), n)
        if any(m in unavailable for m in imports):
            unavailable.add(n)
            continue
        deps = [(m, faithful.get(m, "public")) for m in imports]
        p = replay.hash_json([external, n, source["sha256"], deps])
        assert p == row["fingerprint"] and source["sha256"] == row["source_sha256"], n
        faithful[n] = p
    print(f"Recomputed {len(faithful)} Windows export chain fingerprints (source/receipt only; no imported objects).")
    print("Without a matching GitHub export:", ", ".join(sorted(unavailable)))

def main():
    sys.setrecursionlimit(25000)
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--export", type=Path)
    ap.add_argument("--rss-cap", type=int, default=3600)
    ap.add_argument("--sample-new", type=int, help="request a safe pause after this many newly built objects")
    opt = ap.parse_args()
    visited, fields, missing, _ = collect(ROOT)
    if not (opt.stage or opt.run or opt.export):
        return
    if missing:
        raise SystemExit("incomplete source graph; not compiling")
    verify_windows_export(visited)
    plan = stage(visited, fields)
    print(f"Candidate frozen plan: {len(plan.order)} project and {len(plan.remote)} direct public imports.", flush=True)
    objects = BASE / "first-error-objects"
    if opt.export:
        env, p, rs = check_receipts.verify(objects)
        with opt.export.open("x", encoding="utf8", newline="\n") as out:
            fields_receipts = ("source_sha256", "fingerprint", "object_sha256")
            print("module", *fields_receipts, sep="\t", file=out)
            for m in p.order:
                if m in rs:
                    print(m, *(rs[m][k] for k in fields_receipts), sep="\t", file=out)
        print(f"Exported {len(rs)} real strict Linux object chains.")
    if not opt.run:
        return
    lean = BASE / "toolchain" / "bin" / "lean"
    mlib = BASE / "deps" / "mathlib"
    archives = BASE / "downloads"
    new_built = 0
    sampled = False
    def limited(p, name, l, objs, env, timeout, memory, fp):
        nonlocal new_built, sampled
        free_mib = shutil.disk_usage(objs).free // 2**20
        if free_mib < 850:
            return "FAIL", f"Insufficient remaining local disk ({free_mib} MiB); no compiler spawned.", "disk floor"
        result = compiler(p, name, l, objs, env, timeout, min(memory, opt.rss_cap), fp)
        if result[0] == "BUILD":
            new_built += 1
            if opt.sample_new and new_built >= opt.sample_new:
                with (objs / ".stop-after-module").open("x"):
                    pass
                sampled = True
        return result
    compiler = replay.compile_one
    replay.compile_one = limited
    objects.mkdir(parents=True, exist_ok=True)
    with replay.lock_at(objects / ".replay.lock"):
        public, receipt = replay.public_environment(lean, mlib, archives)
        missing_public = sorted(m for m in plan.remote if not any((d / replay.module_path(m, ".olean")).is_file() for d in public))
        if missing_public:
            raise SystemExit(f"missing public objects: {missing_public}")
        receipt["source_manifest"] = replay.sha_file(CANDIDATE / "MODULES.tsv")
        receipt["driver"] = replay.sha_file(INTAKE / "replay.py")
        receipt["external"] = replay.external_fingerprint(lean, public)
        (objects / "environment.json").write_text(json.dumps(receipt, indent=2) + "\n")
        try:
            replay.run_plan(plan, lean, public, objects, receipt, False, 1, 4096, False)
        except replay.ReplayError as e:
            if not (sampled and str(e).startswith("paused after")):
                raise
        _, _, result = check_receipts.verify(objects)
        if sampled and ROOT not in result:
            print(f"Sample safely paused: {len(result)} real Linux object chains, {new_built} newly built. Candidate not checked.")
            return
        assert len(result) == len(plan.order) and ROOT in result
        print("FIRST-ERROR CANDIDATE verified", result[ROOT]["source_sha256"], result[ROOT]["object_sha256"])

if __name__ == "__main__":
    main()
