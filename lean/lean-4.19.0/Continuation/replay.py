#!/usr/bin/env python3
"""Coordinated Lean 4.19 replay of the original graph coefficient and comparison endpoints."""
import argparse
import csv
import concurrent.futures
import heapq
import contextlib
import hashlib
import tarfile
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

if os.name == "nt":
    import ctypes
    from ctypes import wintypes
    import msvcrt
else:
    import fcntl

SCHEMA = "jsp960-strict-replay-v1"
MOD = re.compile(r"^[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*$")
STRICT = ["--threads=1", "-DwarningAsError=true"]


class ReplayError(Exception):
    pass


def sha_file(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def hash_json(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def module_path(module, suffix):
    if not MOD.fullmatch(module):
        raise ReplayError(f"invalid or unsupported module identifier: {module!r}")
    return Path(*module.split(".")).with_suffix(suffix)


def imports(text, path):
    # Lean nested comments are allowed in the header. Once a normal command
    # is reached, stop, rather than accidentally scanning an example string.
    pos = 1 if text.startswith("\ufeff") else 0
    stop = len(text)
    header = []
    while pos < stop:
        if text.startswith("--", pos):
            nxt = text.find("\n", pos)
            if nxt < 0:
                break
            pos = nxt
        elif text.startswith("/-", pos):
            depth = 1
            pos += 2
            while pos < stop and depth:
                if text.startswith("/-", pos):
                    depth += 1
                    pos += 2
                elif text.startswith("-/", pos):
                    depth -= 1
                    pos += 2
                else:
                    if text[pos] == "\n":
                        header.append("\n")
                    pos += 1
            if depth:
                raise ReplayError(f"unterminated Lean header comment: {path}")
            header.append(" ")
        else:
            # Stop after the first non-import command line, before a string
            # body containing comment delimiters. Only header requires lexing.
            if text[pos] == "\n":
                line = "".join(header).rsplit("\n", 1)[-1].strip()
                if line and line != "prelude" and not line.startswith(("import ", "import\t")):
                    break
            header.append(text[pos])
            pos += 1
    result = []
    for line in "".join(header).splitlines():
        words = line.split()
        if not words or words == ["prelude"]:
            continue
        if words[0] != "import":
            if words[0] in {"public", "private"} and "import" in words[:2]:
                raise ReplayError(f"unsupported Lean import modifier: {path}: {line.strip()}")
            break
        if len(words) < 2:
            raise ReplayError(f"empty/multiline Lean import not supported: {path}: {line.strip()}")
        for name in words[1:]:
            if not MOD.fullmatch(name):
                raise ReplayError(f"unsupported Lean import syntax: {path}: {line.strip()}")
            if name not in result:
                result.append(name)
    return result


@contextlib.contextmanager
def lock_at(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a+b") as lock:
        try:
            if os.name == "nt":
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            raise ReplayError(f"another compiler/cache operation holds {path}") from exc
        yield


def external_fingerprint(lean, external):
    # Hash file contents, not merely the root Git commits or mtimes. A stale
    # transitive public object must not validate a private cached object.
    pack = hashlib.sha256()
    for idx, base in enumerate(external):
        for p in sorted(base.rglob("*.olean")):
            pack.update(f"{idx}:{p.relative_to(base).as_posix()}:{sha_file(p)}\n".encode())
    lib = lean.parent.parent / "lib/lean"
    dynamic = [(p.name, sha_file(p)) for p in sorted(lib.glob("*.so"))]
    if os.name == "nt":
        dynamic = [(p.name, sha_file(p)) for p in sorted(lean.parent.glob("*.dll"))]
    version = subprocess.run([str(lean), "--version"], check=True, capture_output=True, text=True).stdout.strip()
    if "4.19.0" not in version or "6caaee842e94" not in version:
        raise ReplayError(f"unexpected Lean version: {version}")
    return hash_json([SCHEMA, STRICT, version, sha_file(lean), dynamic, pack.hexdigest()])


if os.name == "nt":
    class ProcessMemoryCounters(ctypes.Structure):
        # PROCESS_MEMORY_COUNTERS has two DWORDs followed by eight SIZE_T values.
        _fields_ = [
            ("cb", wintypes.DWORD),
            ("PageFaultCount", wintypes.DWORD),
            ("PeakWorkingSetSize", ctypes.c_size_t),
            ("WorkingSetSize", ctypes.c_size_t),
            ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
            ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
            ("PagefileUsage", ctypes.c_size_t),
            ("PeakPagefileUsage", ctypes.c_size_t),
        ]

    open_process = ctypes.windll.kernel32.OpenProcess
    open_process.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    open_process.restype = wintypes.HANDLE
    close_handle = ctypes.windll.kernel32.CloseHandle
    close_handle.argtypes = [wintypes.HANDLE]
    close_handle.restype = wintypes.BOOL
    get_process_memory_info = ctypes.windll.psapi.GetProcessMemoryInfo
    get_process_memory_info.argtypes = [
        wintypes.HANDLE, ctypes.POINTER(ProcessMemoryCounters), wintypes.DWORD,
    ]
    get_process_memory_info.restype = wintypes.BOOL


def process_rss_kib(pid):
    if os.name == "nt":
        process = open_process(0x0400 | 0x0010, False, pid)
        if not process:
            return 0
        try:
            info = ProcessMemoryCounters()
            size = ctypes.sizeof(info)
            info.cb = size
            if get_process_memory_info(process, ctypes.byref(info), size):
                return info.WorkingSetSize // 1024
            return 0
        finally:
            close_handle(process)
    try:
        status = Path(f"/proc/{pid}/status").read_text()
    except FileNotFoundError:
        return 0
    match = re.search(r"^VmRSS:\s+(\d+)\s+kB", status, re.MULTILINE)
    return int(match.group(1)) if match else 0


def worker_digest():
    return sha_file(HERE / "ReplayWorker.lean")


def valid_compiler(stamp):
    return "worker_sha256" not in stamp or stamp["worker_sha256"] == worker_digest()


def reusable(plan, name, objects, fingerprint):
    _, source, source_digest, deps = plan.local[name]
    state = objects / ".stamps" / module_path(name, ".json")
    dest = objects / module_path(name, ".olean")
    if state.is_file() and dest.is_file():
        try:
            old = json.loads(state.read_text(encoding="utf-8"))
            return (isinstance(old, dict) and valid_compiler(old) and old.get("schema") == SCHEMA
                    and old.get("fingerprint") == fingerprint and old.get("flags") == STRICT
                    and old.get("deps") == deps and old.get("source_sha256") == source_digest
                    and sha_file(source) == source_digest and old.get("object_sha256") == sha_file(dest))
        except (OSError, ValueError, TypeError):
            pass
    return False


def cold_compile(cmd, root, env, started, timeout, memory, temp_log):
    peak_kib = 0
    stopped = ""
    with temp_log.open("wb") as out:
        with subprocess.Popen(cmd, cwd=root, env=env, stdout=out,
                              stderr=subprocess.STDOUT) as process:
            try:
                while process.poll() is None:
                    if time.monotonic() - started > timeout:
                        stopped = f"timeout after {timeout}s"
                        break
                    peak_kib = max(peak_kib, process_rss_kib(process.pid))
                    if peak_kib > memory * 1024:
                        stopped = f"RSS {peak_kib / 1024:.1f} MiB exceeded configured {memory} MiB"
                        break
                    try:
                        process.wait(timeout=0.35)
                    except subprocess.TimeoutExpired:
                        pass
                if stopped and process.poll() is None:
                    process.kill()
                process.wait()
            except BaseException:
                if process.poll() is None:
                    process.kill()
                process.wait()
                raise
    compiler_log = temp_log.read_text(encoding="utf-8", errors="replace").rstrip()
    if stopped:
        compiler_log += f"\nCompiler stopped: {stopped}."
    return process.returncode, compiler_log, peak_kib, stopped


def compile_one(p, name, lean, objects, env, timeout, memory, fingerprint, slot=None,
                review=False):
    root, source, source_digest, mod_deps = p.local[name]
    if sha_file(source) != source_digest:
        raise ReplayError(f"source changed after planning: {name}: {source}")
    dest = objects / module_path(name, ".olean")
    state = objects / ".stamps" / module_path(name, ".json")
    dest.parent.mkdir(parents=True, exist_ok=True)
    state.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".build-", dir=objects) as temp:
        staged = Path(temp) / dest.name
        cmd = [str(lean), *STRICT, f"--root={root}", "-o", str(staged), str(source)]
        started = time.monotonic()
        temp_log = Path(temp) / "compiler.log"
        warm = False
        if slot is not None:
            with temp_log.open("wb") as out:
                status, peak_kib = slot.compile(name, source, staged, mod_deps, out,
                                                timeout, memory, process_rss_kib)
            warm = status == "OK" and staged.is_file()
            if warm:
                compiler_log = temp_log.read_text(encoding="utf8", errors="replace").rstrip()
            else:
                slot.close()
                # Only a negative result can take this shortcut. In repair mode
                # send source diagnostics straight to review, without spending
                # a second compiler launch reproducing the same error.
                if review and status == "FAIL":
                    diagnostic = temp_log.read_text(encoding="utf8", errors="replace").rstrip()
                    if any(line.startswith(f"{source}:") and ": error:" in line
                           for line in diagnostic.splitlines()):
                        return "FAIL", diagnostic, f"{source} (worker error)"
                # Retry transport errors, initializer mismatches, ambiguous
                # failures and all ordinary replay failures in a new process.
                return compile_one(p, name, lean, objects, env, timeout, memory, fingerprint)
        else:
            code, compiler_log, peak_kib, stopped = cold_compile(
                cmd, root, env, started, timeout, memory, temp_log)
            if stopped or code or not staged.is_file():
                return "FAIL", compiler_log, f"{source} (exit {code})"
        if sha_file(source) != source_digest:
            raise ReplayError(f"source changed during compile: {name}: {source}")
        receipt = {"schema": SCHEMA, "fingerprint": fingerprint, "object_sha256": sha_file(staged),
                   "source_sha256": source_digest, "source_path": str(source), "flags": STRICT,
                   "rss_limit_mib": memory, "observed_rss_kib": peak_kib, "deps": mod_deps}
        if warm:
            receipt["worker_sha256"] = slot.pool.digest
        state_tmp = Path(temp) / "receipt.json"
        state_tmp.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        os.replace(staged, dest)
        os.replace(state_tmp, state)
        return "BUILD", compiler_log, f"{time.monotonic() - started:.2f}s {fingerprint} rss={peak_kib / 1024:.0f}MiB"


def ready_imports(p):
    parents = {
        name: {d for d in p.local[name][3] if d in p.local}
        for name in p.order
    }
    children = {name: [] for name in p.order}
    for name in p.order:
        for parent in parents[name]:
            children[parent].append(name)
    # Among ready imports, release the longest downstream chain first.
    # The original traversal order breaks ties deterministically.
    height = {}
    for name in reversed(p.order):
        height[name] = 1 + max((height[c] for c in children[name]), default=0)
    order = {name: (-height[name], i) for i, name in enumerate(p.order)}
    ready = [(order[name], name) for name, keys in parents.items() if not keys]
    heapq.heapify(ready)
    return ready, parents, children, order



def available_mib():
    if os.name == "nt":
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("size", wintypes.DWORD), ("load", wintypes.DWORD)] + [
                (key, ctypes.c_ulonglong) for key in (
                    "total", "available", "total_page", "avail_page", "total_virtual", "avail_virtual", "extended")]
        info = MemoryStatus()
        info.size = ctypes.sizeof(info)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(info)):
            return info.available // (1024 * 1024)
    if Path("/proc/meminfo").exists():
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) // 1024
    return None


def reload_failures(plan, receipt, requested, objects, failed, verified):
    manifest = HERE / "MODULES.tsv"
    if sha_file(manifest) != requested:
        raise ReplayError("unexpected replacement manifest")
    fresh = Closure()
    if sha_file(manifest) != requested or fresh.local.keys() != plan.local.keys():
        raise ReplayError("repair changed manifest during validation or changed module set")
    dirty = {m for m in fresh.local if fresh.local[m] != plan.local[m]}
    # A failed vertex never released any of its descendants. A correction
    # to one of those blocked sources is safe in the same transaction if
    # its import list is unchanged. It must still wait for all its parents.
    retry = dirty.intersection(failed)
    blocked = set(retry)
    for m in plan.order:
        if any(dep in blocked for dep in plan.local[m][3]):
            blocked.add(m)
    if not retry or not dirty.issubset(blocked) or blocked.intersection(verified):
        raise ReplayError("a repair must be confined to failed sources and their blocked descendants")
    for m in dirty - retry:
        if fresh.local[m][3] != plan.local[m][3]:
            raise ReplayError(f"changed imports at blocked module {m}")
    ancestors = set()
    stack = list(retry)
    while stack:
        m = stack.pop()
        if m in dirty:
            old_imports, new_imports = plan.local[m][3], fresh.local[m][3]
            added = set(new_imports) - set(old_imports)
            if not added.issubset(verified) or [d for d in new_imports if d not in added] != old_imports:
                raise ReplayError(f"only already-verified imports may be added at {m}; restart the driver")
        for dep in fresh.local[m][3]:
            if dep in fresh.local and dep not in ancestors:
                ancestors.add(dep)
                stack.append(dep)
    for m in ancestors:
        if m not in verified or not reusable(fresh, m, objects, verified[m]):
            raise ReplayError(f"changed transitive dependency at {m}")
    # A failed vertex has never released a child. Hence its descendants
    # cannot be pending or reused. Their future pins use the new digest.
    for m in sorted(dirty):
        print("REPAIR", m, plan.local[m][2], fresh.local[m][2], flush=True)
    receipt["source_manifest"] = requested
    (objects / "environment.json").write_text(json.dumps(receipt, indent=2), encoding="utf8")
    return fresh, sorted(retry)


def run_plan(plan, lean, public, objects, receipt, keep_going, jobs, reserve, repair, warm=False):
    external = receipt["external"]
    request = objects / ".retry-manifest"
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *public]))
    env["LEAN_NUM_THREADS"] = "1"
    env["PATH"] = f"{lean.parent}{os.pathsep}{env.get('PATH', '')}"
    verified, failed, pending = {}, [], {}
    ready, parents, children, order = ready_imports(plan)
    # Recheck the entire dependency-closed cached portion in one topological
    # pass. Receipt reads do not launch a worker or incur its memory delay.
    for name in plan.order:
        _, _, source, deps = plan.local[name]
        if parents[name]:
            continue
        pin = hash_json([external, name, source, [(d, verified.get(d, "public")) for d in deps]])
        if reusable(plan, name, objects, pin):
            verified[name] = pin
            for child in children[name]:
                parents[child].remove(name)
    ready = [(order[name], name) for name, ps in parents.items() if not ps and name not in verified]
    heapq.heapify(ready)
    last_launch = 0.0
    n = len(order)
    halt = False
    workers = None
    if warm:
        from warm import WarmPool
        cmd = [str(lean), *STRICT, "--run", str(HERE / "ReplayWorker.lean")]
        workers = WarmPool(plan, cmd, HERE, env, worker_digest())
    cleanup = contextlib.closing(workers) if workers else contextlib.nullcontext()
    with cleanup, (objects / "replay.log").open("a", encoding="utf8") as log, \
            concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        print(f"external={external} modules={n} jobs={jobs} reserve={reserve}", file=log, flush=True)
        print(f"Verified {len(verified)} reusable receipts.", flush=True)
        for i, (name, pin) in enumerate(verified.items(), start=1):
            print(f"{i}/{n} REUSE {name} {pin}", file=log)
        log.flush()
        while ready or pending or (failed and repair and not halt):
            halt = halt or (objects / ".stop-after-module").exists()
            if failed and repair and not halt and request.is_file():
                requested = request.read_text(encoding="ascii").strip()
                if requested != receipt["source_manifest"]:
                    fresh, retry = reload_failures(plan, receipt, requested, objects, failed, verified)
                    for name in retry:
                        failed.remove(name)
                        print("REPAIR", name, plan.local[name][2], fresh.local[name][2], file=log, flush=True)
                        heapq.heappush(ready, (order[name], name))
                    plan = fresh
                    if workers:
                        workers.update(plan)
            while ready and not halt and len(pending) < jobs:
                free = available_mib()
                stagger = time.monotonic() - last_launch < 2
                if workers:
                    selected = workers.take(ready, pending, free, reserve, stagger)
                    if selected is None:
                        break
                    name, slot, starting = selected
                else:
                    if pending and (free is None or free < reserve + 3072 or stagger):
                        break
                    _, name = heapq.heappop(ready)
                    slot, starting = None, True
                _, _, source, deps = plan.local[name]
                if any(d in plan.local and d not in verified for d in deps):
                    raise ReplayError(f"unverified dependency for {name}")
                pin = hash_json([external, name, source, [(d, verified.get(d, "public")) for d in deps]])
                job = pool.submit(compile_one, plan, name, lean, objects, env, 1800, 6500, pin, slot, repair)
                pending[job] = (name, pin, slot)
                if starting:
                    last_launch = time.monotonic()
            if not pending:
                if failed and repair and not halt:
                    if workers:
                        workers.close()
                    time.sleep(3)
                    continue
                break
            complete, _ = concurrent.futures.wait(pending, timeout=2, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in complete:
                name, pin, slot = pending.pop(job)
                state, body, detail = job.result()
                if workers:
                    workers.release(slot)
                i = len(verified) + len(failed) + 1
                msg = f"{i}/{n} {state} {name} {detail}"
                if i == 1 or i % 10 == 0 or state == "FAIL":
                    print(msg, flush=True)
                print(msg, file=log, flush=True)
                if body:
                    print(body, file=log, flush=True)
                if state == "FAIL":
                    failed.append(name)
                    halt = halt or not keep_going
                    continue
                verified[name] = pin
                for child in children[name]:
                    parents[child].remove(name)
                    if not parents[child]:
                        heapq.heappush(ready, (order[child], child))
    if failed:
        raise ReplayError(f"{len(failed)} failed, {n-len(verified)-len(failed)} unbuilt. See replay.log")
    if len(verified) != n:
        raise ReplayError(f"paused after {len(verified)} modules")
    if repair:
        fresh = Closure()
        if plan.local != fresh.local or sha_file(HERE / "MODULES.tsv") != receipt["source_manifest"]:
            raise ReplayError("changed inputs before final check")
        for name in fresh.order:
            if not reusable(fresh, name, objects, verified[name]):
                raise ReplayError(f"changed object before final check at {name}")
        if external_fingerprint(lean, public) != external:
            raise ReplayError("changed public object fingerprint")
    print(f"Strict closure verified for {len(verified)} modules.", flush=True)


PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
MANIFEST = "5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752"
ROOT = "ActualThinPathAxiomAudit"
HERE = Path(__file__).resolve().parent
TARGETS = ("uniformDeletion_C4_coefficient_eight_thirds",
           "uniformDeletion_matched_edge_count_tv_one",
           "uniformDeletion_same_edge_count_mixture_tv_one")


def package_sources(path, rev, archive):
    if archive:
        with tarfile.open(archive, "r:gz") as tar:
            if tar.pax_headers.get("comment") != rev:
                raise ReplayError(f"unrecognized source archive at {archive}")
            files = {}
            for item in tar:
                if not item.isfile() or not item.name.endswith(".lean"):
                    continue
                rel = item.name.split("/", 1)[1]
                if ".." in rel.split("/") or rel.startswith("/"):
                    raise ReplayError(f"unsafe archive path {rel}")
                files[rel] = hashlib.sha256(tar.extractfile(item).read()).hexdigest()
                if sha_file(path / rel) != files[rel]:
                    raise ReplayError(f"mismatched package source {path / rel}")
        return [rev, sha_file(archive), len(files), hash_json(files)]
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != rev:
        raise ReplayError(f"unrecognized package revision at {path}")
    subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    return [rev, "git"]


def public_environment(lean, mathlib, archives):
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "4.19.0" not in version or "6caaee842e94" not in version:
        raise ReplayError(f"unexpected compiler {version}")
    pin = mathlib / "lake-manifest.json"
    if sha_file(pin) != MANIFEST:
        raise ReplayError(f"unexpected mathlib manifest {pin}")
    manifest = json.loads(pin.read_bytes())
    inputs = [("mathlib", mathlib, PIN)]
    inputs.extend((pkg["name"], mathlib / manifest["packagesDir"] / pkg["name"], pkg["rev"])
                  for pkg in manifest["packages"])
    identities = {}
    for name, path, rev in inputs:
        archive = archives / (name + ".tar.gz") if archives else None
        identities[name] = package_sources(path, rev, archive)
    paths = [path / ".lake/build/lib/lean" for _, path, _ in inputs]
    paths.append(lean.parent.parent / "lib/lean")
    return paths, {"compiler": version, "compiler_sha256": sha_file(lean), "packages": identities}


class Closure:
    def __init__(self):
        self.local, self.order, self.remote = {}, [], set()
        with (HERE / "MODULES.tsv").open(encoding="utf8", newline="") as f:
            entries = list(csv.DictReader(f, delimiter="\t"))
        manifest = {row["module"]: row for row in entries}
        if len(entries) != len(manifest):
            raise ReplayError("duplicate module names")
        active = set()

        def visit(name):
            if name in self.local:
                return
            if name in active:
                raise ReplayError(f"import cycle at {name}")
            if name not in manifest:
                if name.split(".")[0] not in {"Lean", "Mathlib", "Init", "Batteries", "Aesop", "Qq", "ProofWidgets", "Std"}:
                    raise ReplayError(f"unlisted private source {name}")
                self.remote.add(name)
                return
            row = manifest[name]
            root = {"shared": HERE.parent / "Sources", "continuation": HERE / "Sources"}[row["provider"]]
            path = root / module_path(name, ".lean")
            raw = path.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            oid = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if digest != row["sha256"] or oid != row["git_blob"]:
                raise ReplayError(f"source mismatch {path}")
            deps = imports(raw.decode("utf-8"), path)
            active.add(name)
            for dep in deps:
                visit(dep)
            active.remove(name)
            self.order.append(name)
            self.local[name] = (root, path, digest, deps)

        visit(ROOT)
        if len(self.order) != len(entries):
            raise ReplayError("unreachable sources in the manifest")


def audit(lean, public, objects):
    src = "import " + ROOT + "\n"
    for name in TARGETS:
        src += "#check JSP960.TrueFourCycle." + name + "\n"
        src += "#print axioms JSP960.TrueFourCycle." + name + "\n"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *public])))
    result = subprocess.run([str(lean), *STRICT, "--stdin"], env=env, input=src.encode(),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (objects / "axioms.txt").write_bytes(result.stdout)
    result.check_returncode()
    text = result.stdout.decode("utf8")
    for name in TARGETS:
        pat = re.escape("'JSP960.TrueFourCycle." + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pat, text)
        if not match or set(re.findall(r"[\w.]+", match.group(1))) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ReplayError(f"unverified axioms for {name}")
    print(text, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan-only", action="store_true")
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--archives", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--objects", type=Path)
    parser.add_argument("--warm", action="store_true", help="reuse mapped imports in isolated Lean environments")
    parser.add_argument("--keep-going", action="store_true")
    parser.add_argument("--review-repairs", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--reserve-mib", type=int, default=6144)
    args = parser.parse_args()
    if args.jobs < 1 or args.reserve_mib < 0:
        parser.error("invalid concurrency or memory reserve")
    plan = Closure()
    print(f"{len(plan.order)} pinned modules, {len(plan.remote)} direct public imports", flush=True)
    if args.plan_only:
        return
    if not args.mathlib or not args.lean or not args.objects:
        parser.error("provide --lean, --mathlib and --objects")
    lean, objects = args.lean.resolve(), args.objects.resolve()
    objects.mkdir(parents=True, exist_ok=True)
    with lock_at(objects / ".replay.lock"):
        public, receipt = public_environment(lean, args.mathlib.resolve(), args.archives)
        for name in plan.remote:
            if not any((d / module_path(name, ".olean")).is_file() for d in public):
                raise ReplayError(f"missing public object {name}")
        receipt["source_manifest"] = sha_file(HERE / "MODULES.tsv")
        receipt["driver"] = sha_file(Path(__file__))
        if args.warm:
            receipt["worker_sha256"] = worker_digest()
            receipt["scheduler_sha256"] = sha_file(HERE / "warm.py")
            receipt["transport_sha256"] = sha_file(HERE / "lean_worker.py")
        receipt["external"] = external_fingerprint(lean, public)
        print("External fingerprint", receipt["external"], flush=True)
        (objects / "environment.json").write_text(json.dumps(receipt, indent=2), encoding="utf8")
        run_plan(plan, lean, public, objects, receipt, args.keep_going or args.review_repairs,
                 args.jobs, args.reserve_mib, args.review_repairs, args.warm)
        audit(lean, public, objects)


if __name__ == "__main__":
    sys.setrecursionlimit(25000)
    main()
