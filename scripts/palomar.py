"""Local checks for the QRS Palomar entries. See docs/palomar/README.md."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import yaml

from check_lean_sources import check_ref, measure
from lake_roots import ROOT, MARK, render

VERSION = "leanprover/lean4:v4.37.1"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
PIPELINE = "44e9b92236abf993fa0e97c7d01046bd661a8d61"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
CONFIG_KEYS = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
STEPS = ("resolve_dependencies", "build_solution", "build_challenge", "export_solution",
         "export_challenge", "compare_statements", "check_axioms")
OUTPUT = ROOT / ".lake/palomar"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run(*args, cwd=ROOT, input=None):
    return subprocess.check_output(args, cwd=cwd, input=input).decode("utf-8")


def unique(items):
    result = {}
    for k, v in items:
        require(k not in result, f"duplicate key {k!r}")
        result[k] = v
    return result


class MetadataLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        for k, _ in node.value:
            require(k.tag != "tag:yaml.org,2002:merge", "YAML merges are forbidden")
        return unique(self.construct_pairs(node, deep=deep))


def read(path, limit=1024**2):
    require(path.is_file() and not path.is_symlink() and path.resolve() == path.absolute(),
            f"missing, linked or indirect path {path}")
    require(0 < path.stat().st_size <= limit, f"invalid file size for {path}")
    return path.read_bytes().decode("utf-8")


def require_empty_build(root):
    """Check the QRS object directory before the first target. Never clear it."""
    lake = tomllib.loads(read(root / "lakefile.toml"))
    require(not {"buildDir", "leanLibDir", "irDir", "nativeLibDir", "binDir"} & lake.keys(),
            "cold build requires the standard Lake output paths")
    build = root / ".lake/build"
    require(not build.is_symlink() and build.resolve() == build.absolute(),
            "indirect project build directory")
    require(not build.exists() or (build.is_dir() and not any(build.iterdir())),
            "project build directory is not empty, use a fresh checkout for --cold")


def config(path, official=None):
    cfg = json.loads(read(path), object_pairs_hook=unique)
    require(isinstance(cfg, dict) and CONFIG_KEYS <= cfg.keys()
            and cfg.keys() <= CONFIG_KEYS | {"definition_names"}, f"unexpected fields in {path}")
    require(cfg.get("definition_names", []) == [], f"unexpected definition holes in {path}")
    names = cfg["theorem_names"]
    require(isinstance(names, list) and names and all(isinstance(n, str) and MODULE.fullmatch(n) for n in names)
            and len(names) == len(set(names)), f"invalid theorem list in {path}")
    require(isinstance(cfg["permitted_axioms"], list) and len(cfg["permitted_axioms"]) == 3
            and set(cfg["permitted_axioms"]) == STANDARD, f"unexpected axiom list in {path}")
    for role in ("challenge", "solution"):
        name = cfg[f"{role}_module"]
        require(isinstance(name, str) and MODULE.fullmatch(name)
                and name == ".".join((*path.parent.parts, role.title())),
                f"unexpected {role} module {name} in {path}")
    challenge = read(path.with_name("Challenge.lean"), 100 * 1024).encode()
    lines, module = measure(challenge)
    require(module and lines <= 1000, f"invalid Challenge header or line count in {path}")
    require(len(re.findall(rb"\bsorry\b", challenge)) == len(names), f"unexpected Challenge holes in {path}")
    solution = read(path.with_name("Solution.lean"))
    require(measure(solution.encode())[1] and not re.search(
        r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|axiom)\b", solution),
        f"check Solution in {path.parent}")
    meta = path.with_name("formalization.yaml")
    data = yaml.load(read(meta, 256 * 1024), Loader=MetadataLoader)
    if official:
        official(meta)
    require(data["version"] == "v0.4" and data["project"]["license"] == "Apache-2.0",
            f"unexpected metadata version or licence in {meta}")
    for key in ("name", "description", "authors", "responsible_maintainers"):
        require(data["project"][key], f"missing {key} in {meta}")
    require(data["automation"]["methods"] and data["review"]["status"] and data["sources"],
            f"missing provenance in {meta}")
    require(all(type(data["status"][k]) is int and data["status"][k] == 0
                for k in ("sorry_count", "sorry_in_definitions"))
            and sorted(data["status"]["axioms"]) == sorted(STANDARD), f"invalid proof status in {meta}")
    statements = data["alignment"]["statements"]
    require(sorted(s["lean"] for s in statements) == sorted(names)
            and all(s["source"] and s.get("module", cfg["solution_module"]) == cfg["solution_module"]
                    for s in statements), f"statement map does not match {path}")
    return cfg, (lines, len(challenge))


def toolchain(snapshot=None):
    require(read(Path("lean-toolchain")).strip() == VERSION, "wrong repository toolchain")
    lake = read(Path("lakefile.toml"))
    tracked = None
    if snapshot:
        tracked = set(run("git", "ls-tree", "-r", "-z", "--name-only", snapshot).split("\0"))
    require(not Path("lakefile.lean").exists() and lake.endswith(render(tracked=tracked)) and lake.count(MARK) == 1,
            "stale or ambiguous Lake project, see scripts/lake_roots.py")
    deps = tomllib.loads(lake)["require"]
    require(len(deps) == 1 and deps[0]["name"] == "mathlib" and deps[0]["rev"] == MATHLIB
            and deps[0]["git"].removesuffix(".git") == "https://github.com/leanprover-community/mathlib4",
            "unexpected direct dependency")
    manifest = json.loads(read(Path("lake-manifest.json")), object_pairs_hook=unique)
    require(manifest["packagesDir"] == ".lake/packages", "unexpected package directory")
    pins = unique((p["name"], p) for p in manifest["packages"])
    lib = Path(".lake/packages/mathlib")
    require(read(lib / "lean-toolchain").strip() == VERSION and pins["mathlib"]["rev"] == MATHLIB,
            "Mathlib release mismatch")
    upstream = json.loads(read(lib / "lake-manifest.json"))
    origin = {p["name"]: (p["url"], p["rev"]) for p in upstream["packages"]}
    origin["mathlib"] = deps[0]["git"], MATHLIB
    require({k: (p["url"], p["rev"]) for k, p in pins.items()} == origin,
            "dependencies differ from the pinned Mathlib manifest")
    for name, pin in pins.items():
        require(pin["type"] == "git" and re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", pin["url"])
                and re.fullmatch(r"[0-9a-f]{40}", pin["rev"]), f"invalid package pin {name}")
        pkg = lib.parent / name
        require(run("git", "rev-parse", "HEAD", cwd=pkg).strip() == pin["rev"]
                and not run("git", "status", "--porcelain", "--", "*.lean", "lean-toolchain",
                            "lakefile.toml", "lake-manifest.json", cwd=pkg), f"modified dependency {name}")
    prefix = Path(run("lean", "--print-prefix").strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require("6be762c4573d467cf3159beda61a8e74cc269a36" in run(lean, "--version"), "unexpected Lean")
    return lean, {(lib.parent / name).resolve() for name in pins} | {
        (prefix / "src/lean").resolve(), (prefix / "src/lean/lake").resolve()}


def headers(lean, paths, *, local=False):
    # Stay below the native Windows command-line limit.
    files = list(paths)
    for start in range(0, len(files), 64):
        batch = files[start:start + 64]
        rows = json.loads(run(lean, "--deps-json", *batch))["imports"]
        require(len(rows) == len(batch), "truncated --deps-json output")
        for path, row in zip(batch, rows):
            require(not row["errors"] and (not local or row["result"]["isModule"]),
                    f"invalid Lean header {path}: {row['errors']}")
            yield path, {entry["module"] for entry in row["result"]["imports"]}


def scan_checkout(lean):
    paths = []
    for directory, dirs, files in os.walk("."):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
        for name in files:
            if name.endswith(".lean") and name != "lakefile.lean":
                paths.append(Path(directory) / name)
    print(f"Checked {sum(1 for _ in headers(lean, paths, local=True))} Lean headers with --deps-json.")


def challenge_closures(lean, trusted, configs):
    require(os.getenv("LEAN_SRC_PATH"), "invoke this script with lake env python3")
    search = list(dict.fromkeys(Path(r).resolve() for r in os.environ["LEAN_SRC_PATH"].split(os.pathsep) if r))
    search.append((lean.parents[1] / "src/lean").resolve())
    # Avoid one stat call per search root for every transitive import.
    tops = {root: {entry.stem if entry.is_file() else entry.name for entry in root.iterdir()}
            for root in search if root.is_dir()}

    def locate(name, project=False):
        parts = name.split(".")
        suffix = Path(*parts).with_suffix(".lean")
        for root, entries in tops.items():
            if parts[0] not in entries:
                continue
            path = root / suffix
            if path.is_file() or path.is_symlink():
                require(not path.is_symlink() and path.resolve() == path
                        and (path == ROOT / suffix if project else root in trusted),
                        f"unexpected source for {name}: {path}")
                return path
        raise ValueError(f"cannot resolve {name}")

    pending = {}
    for cfg in configs.values():
        for key in ("challenge_module", "solution_module"):
            locate(cfg[key], project=True)
        name = cfg["challenge_module"]
        pending[name] = locate(name, project=True)
    graph = {}
    while pending:
        reverse = unique((p, name) for name, p in pending.items())
        for path, imports in headers(lean, reverse):
            graph[reverse[path]] = imports
        wanted = {m for k in pending for m in graph[k]}
        # A Challenge-to-Challenge edge is forbidden too.
        pending = {m: locate(m) for m in wanted if m not in graph or m in
                   {cfg["challenge_module"] for cfg in configs.values()}}
    counts = {}
    for name, cfg in configs.items():
        todo, seen = [cfg["challenge_module"]], set()
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(graph[m])
        counts[name] = len(seen) - 1
    return counts


def axioms(lean, cfg):
    names = cfg["theorem_names"]
    source = "import " + cfg["solution_module"] + "\n"
    source += "".join(f"#print axioms {name}\n" for name in names)
    text = run(lean, "--stdin", input=source.encode())
    records = {}
    for name in names:
        match = re.search("'" + re.escape(name) + r"'\s+depends on axioms:\s*\[([^\]]*)\]", text)
        if match:
            found = {x.strip() for x in match[1].split(",") if x.strip()}
        else:
            require(f"'{name}' does not depend on any axioms" in text, f"missing axiom report for {name}")
            found = set()
        require(found <= STANDARD, f"unexpected axioms for {name}: {found - STANDARD}")
        records[name] = sorted(found)
    return records


def compare(name, path, cfg, no_sandbox):
    cmd = ["lake", "comparator", "--config", str(path), "--json"]
    if no_sandbox:
        cmd.append("--inadvisably-no-sandbox")
    log = OUTPUT / f"{name}.json"
    with log.open("wb") as f:
        proc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"Comparator failed for {name}, see {log}")
    return verdict(json.loads(log.read_bytes(), object_pairs_hook=unique), cfg, no_sandbox, name)


def verdict(result, cfg, no_sandbox, name):
    require(result["judgement"] == "accepted" and type(result["sandboxed"]) is bool
            and (no_sandbox or result["sandboxed"]), f"unexpected Comparator verdict for {name}")
    report = result["report"]
    # Lean encodes an omitted optional list as null and an explicit empty list as [].
    require(report["config"] == {"definition_names": None, **cfg}, f"Comparator checked different targets for {name}")
    for step in STEPS:
        require(report[step]["judgement"] == "success", f"{step} failed for {name}")
    require(report["kernel_reports"]["Lean default"]["judgement"] == "success",
            f"Lean kernel rejected {name}")
    return {"version": result["version"], "verdict": result["judgement"],
            "sandboxed": result["sandboxed"], **{step: report[step]["judgement"] for step in STEPS},
            "Lean default": report["kernel_reports"]["Lean default"]["judgement"]}


def acceptance_record(name, receipt):
    """Issue 34 draft, including only the checks performed on this commit."""
    sha = receipt["checked_commit"]
    require(sha and re.fullmatch("[0-9a-f]{40}", sha), "records require a clean snapshot")
    item = receipt["entries"][name]
    path = Path(item["config"])
    meta = path.with_name("formalization.yaml")
    data = yaml.load(read(meta, 256 * 1024), Loader=MetadataLoader)
    sources = {s["lean"]: s["source"] for s in data["alignment"]["statements"]}
    guide = Path("docs/palomar/QRS-REPRESENTATION.md") if name == "QRS" else path.with_name("README.md")
    base = f"https://github.com/ChanTinPing/QRS/blob/{sha}"
    stats = receipt["git_tree"]
    report = item["comparator"]
    warning = "，超过建议展示长度" if item["lines"] > 300 or item["bytes"] > 32 * 1024 else ""
    lines = [
        f"### Palomar 验收记录 · {name}", "",
        f"[ChanTinPing/QRS](https://github.com/ChanTinPing/QRS/tree/{sha}) · `{sha}`",
        f"项目目录为仓库根。配置 [{path.as_posix()}]({base}/{path.as_posix()}) · "
        f"元数据 [{meta.as_posix()}]({base}/{meta.as_posix()}) · [论文对照]({base}/{guide.as_posix()})", "",
        f"- [x] 本地 Git 快照有 {stats['tracked_bytes']:,} 字节、{stats['lean_files']:,} 个 Lean 源文件，"
        f"最长 {stats['longest_lean_file_lines']:,} 行。源码规模和模块头检查已通过。",
        f"- [x] 工具链 `{VERSION}`，Mathlib `{MATHLIB}`，依赖按 manifest 检出。",
        f"- [x] Challenge 共 {item['lines']} 行、{item['bytes']:,} 字节{warning}。"
        f"递归导入 {item['trusted_imports']:,} 个受信任模块，两端构建及公理检查通过。",
        f"- [x] 本地 Comparator `{report['version']}` 结果为 `{report['verdict']}`，"
        f"沙箱{'开启' if report['sandboxed'] else '关闭'}。"
    ]
    if receipt.get("empty_build_at_start"):
        lines.append("- [x] 本批次构建前已确认项目构建目录为空。外部依赖可使用缓存，批内各配置共享已构建的模块。")
    if receipt["headers_checked"]:
        lines.append("- [x] 已用 Lean 解析检出目录的所有模块头。")
    if receipt["validator"]:
        lines.append(f"- [x] 本地使用 `{receipt['validator']}` 中的源码及元数据检查脚本。")
    lines.extend(["", "| 论文位置 | Lean 声明 | 实际传递公理 |", "| --- | --- | --- |"])
    for theorem in item["theorems"]:
        source = " ".join(sources[theorem].split()).replace("|", r"\|")
        axioms_found = ", ".join(f"`{a}`" for a in item["axioms"][theorem]) or "无"
        lines.append(f"| {source} | `{theorem}` | {axioms_found} |")
    lines.extend(["", "| Comparator 检查 | 结果 |", "| --- | --- |"])
    for step in (*STEPS, "Lean default"):
        lines.append(f"| `{step}` | {report[step]} |")
    lines.extend(["", "#### 论文与形式化范围", ""])
    for source in data["sources"]:
        if source["relationship"] in {"formalizes", "adapts", "independently-proves"}:
            title = " ".join(source["title"].split())
            url = source.get("location")
            label = f"[{title}]({url})" if url else title
            lines.append(f"- {label} · `{source['relationship']}`")
    lines.extend(["", data["status"]["scope"], "",
                  f"前例、相关形式化和贡献分工见[本条元数据]({base}/{meta.as_posix()})。"
                  f"已记录的审核状态为 `{data['review']['status']}`。"])
    if data["review"].get("notes"):
        lines.extend(["", data["review"]["notes"].strip()])
    lines.extend(["", "#### 尚需单独核实", "",
                  ("- [ ] 核实此 SHA 的公开访问和既有登记 ID。" if receipt.get("empty_build_at_start")
                   else "- [ ] 核实此 SHA 的公开访问、既有登记 ID 和独立干净构建。"),
                  f"- [ ] 核实全仓存档再分发权。元数据填写 `{data['project']['license']}`，"
                  f"见[许可范围]({base}/LICENSE-SCOPE.md)。",
                  "- [ ] 投稿前复核论文版本、假设与范围、未覆盖部分、研究价值、前例、相关形式化及贡献披露。",
                  "- [ ] 补充该 SHA 的官方 full 预检链接、验证器版本、机械报告和例外说明。",
                  "- [ ] 由用户确认投稿快照及授权关系，另记平台正式验证结果。",
                  "- [ ] 私下展示审核及公开范围，由用户单独决定是否登记。",
                  "- [ ] 若已登记，记录公开 ID、版本、链接及归档核对结果。", ""])
    return "\n".join(lines)


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="QRS for the root entry or a directory name under Palomar")
    parser.add_argument("--snapshot", action="store_true", help="require clean HEAD and audit the entire Git tree")
    parser.add_argument("--headers", action="store_true", help="confirm all local module headers with Lean")
    parser.add_argument("--official", type=Path, help="use pinned PalomarSubmission metadata and source checks")
    parser.add_argument("--build", action="store_true", help="build both modules and check #print axioms")
    parser.add_argument("--cold", action="store_true", help="require an empty project build directory at the start")
    parser.add_argument("--compare", action="store_true", help="also run Comparator on every selected entry")
    parser.add_argument("--no-sandbox", action="store_true", help="only for a trusted checkout and local comparison")
    args = parser.parse_args()
    require(not args.no_sandbox or args.compare, "--no-sandbox requires --compare")
    require(not args.cold or (args.snapshot and (args.build or args.compare)),
            "--cold requires --snapshot and either --build or --compare")
    paths = {"QRS": Path("comparator.json")}
    paths.update({p.parent.name: p for p in sorted(Path("Palomar").glob("*/comparator.json"))})
    selected = args.names or list(paths)
    require(len(selected) == len(set(selected)) and set(selected) <= paths.keys(), f"choose from {list(paths)}")
    sha = run("git", "rev-parse", "HEAD").strip()
    stats = {}
    if args.snapshot:
        require(not run("git", "status", "--porcelain"), "commit or isolate local changes before --snapshot")
        require(check_ref(ROOT, sha, True, stats=stats) == 0, "Git source audit failed")
    official = None
    source_report = None
    if args.official:
        require(run("git", "rev-parse", "HEAD", cwd=args.official).strip() == PIPELINE
                and not run("git", "status", "--porcelain", cwd=args.official), "wrong or dirty validator checkout")
        sys.path.insert(0, str(args.official.resolve()))
        from scripts.submission_contract import load_formalization_metadata
        official = load_formalization_metadata
        if args.headers or args.snapshot:
            from scripts.source_requirements import inspect_lean_sources
            source_report, issues = inspect_lean_sources(ROOT)
            require(not issues, f"source requirements failed: {issues[:5]}")
            print(f"Palomar source check passed on {source_report['files_checked']} files.", flush=True)
    configs = {}
    results = {}
    for name in selected:
        cfg, (lines, size) = config(paths[name], official)
        configs[name] = cfg
        results[name] = {"config": paths[name].as_posix(), "lines": lines, "bytes": size,
                         "theorems": cfg["theorem_names"]}
        warning = " (display warning)" if lines > 300 or size > 32 * 1024 else ""
        print(f"{name}: {len(cfg['theorem_names'])} statements, {lines} lines, {size} bytes{warning}", flush=True)
    lean, trusted = toolchain(sha if args.snapshot else None)
    if args.headers:
        scan_checkout(lean)
    counts = challenge_closures(lean, trusted, configs)
    print("Trusted Challenge imports, transitively:", counts, flush=True)
    OUTPUT.mkdir(parents=True, exist_ok=True)
    if args.cold:
        require_empty_build(ROOT)
        print(f"Verified empty project build directory at {sha}. Building all selected targets.", flush=True)
        targets = ["+" + cfg[part] for cfg in configs.values() for part in ("challenge_module", "solution_module")]
        subprocess.run(["lake", "build", *targets], check=True)
    for name, cfg in configs.items():
        results[name]["trusted_imports"] = counts[name]
        if args.build or args.compare:
            if not args.cold:
                print(f"Building {name}", flush=True)
                subprocess.run(["lake", "build", "+" + cfg["challenge_module"],
                                "+" + cfg["solution_module"]], check=True)
            print(f"Checking axioms for {name}", flush=True)
            results[name]["axioms"] = axioms(lean, cfg)
        if args.compare:
            results[name]["comparator"] = compare(name, paths[name], cfg, args.no_sandbox)
            print(f"{name}: Comparator accepted.", flush=True)
    if args.snapshot:
        require(not run("git", "status", "--porcelain") and run("git", "rev-parse", "HEAD").strip() == sha,
                "checkout changed during verification")
    receipt = {"checked_commit": sha if args.snapshot else None, "validator": PIPELINE if official else None,
               "empty_build_at_start": args.cold,
               "source_requirements": source_report, "headers_checked": args.headers,
               "git_tree": stats if args.snapshot else None, "entries": results}
    if args.snapshot and args.compare:
        for name in configs:
            (OUTPUT / f"{name}.md").write_text(acceptance_record(name, receipt), encoding="utf-8", newline="\n")
    out = OUTPUT / "local-check.json"
    out.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Local checks completed. Report in {out.relative_to(ROOT)}. No platform verification.")


if __name__ == "__main__":
    main()
