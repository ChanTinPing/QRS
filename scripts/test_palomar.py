"""Run with python3 -B scripts/test_palomar.py. No network, Lean or Git state needed."""
import copy
from contextlib import chdir
import json
from pathlib import Path, PurePosixPath
import subprocess
import tempfile
import unittest
from unittest.mock import mock_open, patch

import yaml

from check_lean_sources import is_artifact, lfs_paths, measure
import lake_roots
import palomar as p


class Sources(unittest.TestCase):
    def test_cold_build_requires_empty_local_outputs(self):
        with tempfile.TemporaryDirectory(dir=p.ROOT) as tmp:
            root = Path(tmp).resolve()
            config = root / "lakefile.toml"
            config.write_text('name = "qrs"\n', encoding="utf-8")
            cached = root / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
            cached.parent.mkdir(parents=True)
            cached.touch()
            p.require_empty_build(root)
            out = root / ".lake/build"
            out.mkdir()
            p.require_empty_build(root)
            config.write_text('buildDir = "other"\n', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "standard Lake"):
                p.require_empty_build(root)
            config.write_text('name = "qrs"\n', encoding="utf-8")
            obj = out / "Solution.olean"
            obj.write_bytes(b"retained")
            with self.assertRaisesRegex(ValueError, "fresh checkout"):
                p.require_empty_build(root)
            self.assertEqual(obj.read_bytes(), b"retained")

    def test_compiled_artifacts(self):
        for name in ("X.ir", "X.olean.private", "X.olean.server", "X.OLEAN", "Y.ILEAN",
                     "Y.oLeAn.PRIVATE", "X.TRACE", "lib/X.DLL", "lib/Y.so"):
            self.assertTrue(is_artifact(PurePosixPath(name)), name)
        for name in ("X.lean", "Y.server", "X.olean.private.txt", "lib/lean/README.md"):
            self.assertFalse(is_artifact(PurePosixPath(name)), name)

    def test_lfs_attributes_use_exact_tree(self):
        names = [b"A.lean", b"data with spaces"]
        sha = "a" * 40
        out = b"A.lean\x00filter\x00unspecified\x00data with spaces\x00filter\x00lfs\x00"
        with patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, out)) as call:
            self.assertEqual(list(lfs_paths(p.ROOT, sha, names)), ["data with spaces"])
            self.assertIn("--source=" + sha, call.call_args.args[0])
            self.assertEqual(call.call_args.kwargs["input"], b"A.lean\x00data with spaces\x00")
        with patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, out[:-1])):
            with self.assertRaisesRegex(RuntimeError, "Incomplete"):
                list(lfs_paths(p.ROOT, sha, names))

    def test_flat_module_case_and_ownership(self):
        def render(name, tracked=None):
            group = ("Example", p.ROOT / "Palomar", [name])
            with patch.object(lake_roots, "groups", return_value=[group]):
                return lake_roots.render(tracked=tracked)
        self.assertIn('"Cube.Challenge"', render("Cube.Challenge", {"Palomar/Cube/Challenge.lean"}))
        for name in ("cube.Challenge", "Cube.challenge"):
            with self.assertRaisesRegex(ValueError, "misspelled"):
                render(name)
        with self.assertRaisesRegex(ValueError, "Git snapshot"):
            render("Cube.Challenge", {"Palomar/Cube/challenge.lean"})

    def test_physical_lines_and_header(self):
        for data, n in [(b"module", 1), (b"module\n", 1), (b"module\r\n\r\n", 2),
                        (b"-- preamble\n/- a /- b -/ c -/\nmodule\n\n", 4),
                        (b"module\n" + b"\n" * 9999, 10000)]:
            self.assertEqual(measure(data), (n, True))
        for data in [b"", b"-- module", b"import Foo\nmodule", b"\xef\xbb\xbfmodule",
                     b"moduleX", b"/-! Docs -/\nmodule", b"/-- Docs -/\nmodule",
                     b"/- unclosed\nmodule", b"/-/-/\nimport Foo"]:
            self.assertFalse(measure(data)[1], data)
        with self.assertRaises(UnicodeDecodeError):
            measure(b"module\n\xff")

    def test_untrusted_import_is_rejected_transitively(self):
        cfg = {"challenge_module": "Challenge", "solution_module": "Solution"}
        def headers(_, paths):
            for path in paths:
                yield path, {"Cube.Challenge"} if path == p.ROOT / "Challenge.lean" else {"Solution"}

        trusted = p.ROOT / "Palomar"
        search = p.os.pathsep.join([str(p.ROOT), str(trusted)])
        with patch.dict(p.os.environ, {"LEAN_SRC_PATH": search}), \
             patch.object(p, "headers", headers):
            # Simulate a trusted dependency which imports a local proof.
            with self.assertRaisesRegex(ValueError, "unexpected source for Solution"):
                p.challenge_closures(p.ROOT / "bin/lean", {trusted}, {"QRS": cfg})


class Papers(unittest.TestCase):
    def test_one_comparison_per_paper(self):
        counts = {"QRS": 23, "Sat3": 2, "ER": 3, "Zigzag": 1, "Regular": 3,
                  "Triangle": 14, "SumFree": 1, "Cube": 1, "SpinGlass": 10}
        with chdir(p.ROOT):
            directories = {key: Path(".") if key == "QRS" else Path("Palomar") / key
                           for key in counts}
            for leaf in ("comparator.json", "formalization.yaml", "Challenge.lean"):
                actual = {Path(leaf), *Path("Palomar").rglob(leaf)}
                self.assertEqual(actual, {d / leaf for d in directories.values()})
            guide = Path("docs/palomar/PAPERS.zh-CN.md").read_text("utf-8")
            rows = [line for line in guide.splitlines() if line.startswith("| [")]
            self.assertEqual(len(rows), len(counts))
            seen = set()
            for paper, directory in directories.items():
                with self.subTest(paper=paper):
                    path = directory / "comparator.json"
                    metadata = directory / "formalization.yaml"
                    cfg, _ = p.config(path)
                    names = cfg["theorem_names"]
                    self.assertEqual(len(names), counts[paper])
                    self.assertFalse(seen.intersection(names))
                    seen.update(names)
                    suffix = f"| {len(names)} | `{path.as_posix()}` | `{metadata.as_posix()}` |"
                    self.assertEqual(sum(row.endswith(suffix) for row in rows), 1)
                    alignment = yaml.safe_load(metadata.read_bytes())["alignment"]["statements"]
                    self.assertCountEqual([item["lean"] for item in alignment], names)
                    self.assertEqual({item["module"] for item in alignment}, {cfg["solution_module"]})
            self.assertEqual(len(seen), 58)


class Entries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {name: (p.ROOT / name).read_text("utf-8") for name in
                     ["comparator.json", "Challenge.lean", "Solution.lean", "formalization.yaml"]}
        cls.cfg = json.loads(cls.files["comparator.json"])
        cls.meta = yaml.safe_load(cls.files["formalization.yaml"])

    def read(self, **replacements):
        files = self.files | replacements
        def read(path, limit=1024**2):
            text = files[path.name]
            p.require(len(text.encode()) <= limit, "file size")
            return text
        with patch.object(p, "read", read):
            return p.config(Path("comparator.json"))

    def test_current_entry(self):
        cfg, (lines, size) = self.read()
        self.assertEqual(cfg, self.cfg)
        self.assertGreater(lines, 0)
        self.assertGreater(size, lines)

    def test_issue_record_binds_the_snapshot_and_preserves_open_decisions(self):
        sha = "a" * 40
        targets = self.cfg["theorem_names"]
        result = {"version": "test", "sandboxed": False, "verdict": "accepted",
                  **{step: "success" for step in (*p.STEPS, "Lean default")}}
        item = {"config": "comparator.json", "theorems": targets, "lines": 301, "bytes": 1500,
                "trusted_imports": 7, "axioms": {k: ["propext"] for k in targets}, "comparator": result}
        receipt = {"checked_commit": sha, "headers_checked": True, "validator": p.PIPELINE,
                   "git_tree": {"tracked_bytes": 3000, "lean_files": 10, "longest_lean_file_lines": 305},
                   "entries": {"QRS": item}}
        with patch.object(p, "read", return_value=self.files["formalization.yaml"]):
            record = p.acceptance_record("QRS", receipt)
        for key in [*targets, *p.STEPS, "Lean default", sha + "/formalization.yaml", p.PIPELINE,
                    self.meta["sources"][0]["location"], self.meta["review"]["notes"].strip(),
                    "Apache-2.0", sha + "/LICENSE-SCOPE.md", "- [ ] 核实全仓存档再分发权",
                    "沙箱关闭", "超过建议展示长度", "- [ ] 补充该 SHA 的官方 full", "单独决定是否登记"]:
            self.assertIn(key, record)
        self.assertNotIn("Quot.sound", record)
        self.assertIn("独立干净构建", record)
        with patch.object(p, "read", return_value=self.files["formalization.yaml"]):
            cold = p.acceptance_record("QRS", receipt | {"empty_build_at_start": True})
        self.assertIn("项目构建目录为空", cold)
        self.assertNotIn("独立干净构建", cold)
        with self.assertRaisesRegex(ValueError, "clean snapshot"):
            p.acceptance_record("QRS", receipt | {"checked_commit": None})

    def test_ambiguous_input(self):
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.read(**{"comparator.json": '{"theorem_names": [],' + self.files["comparator.json"][1:]})
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.read(**{"formalization.yaml": self.files["formalization.yaml"] + "\nversion: v0.4\n"})
        with self.assertRaisesRegex(ValueError, "YAML merges"):
            yaml.load("x: &a {k: v}\ny: {<<: *a}\n", Loader=p.MetadataLoader)

    def test_wrong_target_or_axioms(self):
        for key, value in [("challenge_module", "Solution"), ("solution_module", "solution"),
                           ("theorem_names", ["Foo\n#check Nat"]), ("theorem_names", ["Foo", "Foo"]),
                           ("permitted_axioms", ["propext", "Quot.sound", "sorryAx"]),
                           ("definition_names", ["hole"]), ("definition_names", None),
                           ("extra", "ignored")]:
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.read(**{"comparator.json": json.dumps(self.cfg | {key: value})})

    def test_challenge_limits_and_solution_escape(self):
        for name, text in [("Challenge.lean", "module\n" + "\n" * 1000),
                           ("Challenge.lean", "module\n--" + "x" * 102400),
                           ("Challenge.lean", self.files["Challenge.lean"].replace("sorry", "admit", 1)),
                           ("Solution.lean", "module\naxiom hole : False\n"),
                           ("Solution.lean", "module\ntheorem x : True := by native_decide\n")]:
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.read(**{name: text})

    def test_claimed_scope(self):
        for section, key, value in [("status", "sorry_count", False), ("status", "axioms", []),
                                    ("alignment", "statements", []), ("project", "authors", [])]:
            meta = copy.deepcopy(self.meta)
            meta[section][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.read(**{"formalization.yaml": yaml.safe_dump(meta)})


class Preflight(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = p.ROOT / ".github/workflows/palomar-full-preflight.yml"
        cls.workflow = yaml.load(path.read_text("utf-8"), Loader=yaml.BaseLoader)
        script = cls.workflow["jobs"]["verify-inputs"]["steps"][0]["run"]
        start, *code, end = script.strip().splitlines()
        if start != "python3 - <<'PY'" or end != "PY":
            raise ValueError("unexpected validation step")
        cls.code = compile("\n".join(code), str(path), "exec")

    def options(self, **updates):
        # Only exercise the local input checks with synthetic values. No workflow dispatch.
        env = {"SHA": "d" * 40, "REQ": "x" * 12, "PROJECT": "", "METADATA": "",
               "CFG": "comparator.json", "RELATION": "I am a responsible author or maintainer",
               "GITHUB_OUTPUT": "fixture"}
        sink = mock_open()
        with patch.dict(p.os.environ, env | updates, clear=True), patch("builtins.open", sink):
            exec(self.code, {})
        sink.assert_called_once_with("fixture", "a")
        output = "".join(call.args[0] for call in sink().write.call_args_list)
        self.assertTrue(output.startswith("options="))
        return json.loads(output.removeprefix("options="))

    def test_manual_only_and_pinned(self):
        self.assertEqual(set(self.workflow["on"]), {"workflow_dispatch"})
        relation = self.workflow["on"]["workflow_dispatch"]["inputs"]["authorization_relationship"]
        self.assertNotIn("default", relation)
        self.assertEqual(relation["required"], "true")
        self.assertEqual(self.workflow["permissions"], {"contents": "read"})
        job = self.workflow["jobs"]["palomar-preflight"]
        self.assertEqual(job["uses"], "PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@" +
                         p.PIPELINE)
        self.assertEqual(job["with"]["pipeline_commit"], p.PIPELINE)
        self.assertEqual(job["with"]["mode"], "full")
        self.assertEqual(job["with"]["execution_profile"], "palomar-standard-v1")

    def test_adjacent_metadata_and_root_project(self):
        for path in [p.ROOT / "comparator.json", *(p.ROOT / "Palomar").glob("*/comparator.json")]:
            cfg = path.relative_to(p.ROOT)
            options = self.options(CFG=cfg.as_posix())
            self.assertEqual(options["comparator_config_path"], cfg.as_posix())
            self.assertNotIn("project_path", options)
            self.assertEqual(options["formalization_metadata_path"],
                             cfg.with_name("formalization.yaml").as_posix())

    def test_reject_malformed_or_missing_input(self):
        for key, value in [("REQ", "bad"), ("SHA", "main"), ("RELATION", ""), ("RELATION", "yes"),
                           ("CFG", "../config.json"), ("CFG", "/config.json"), ("CFG", "QRS\\c.json"),
                           ("METADATA", "other.yaml"), ("PROJECT", "Nested")]:
            with self.subTest(field=key), self.assertRaises(SystemExit):
                self.options(**{key: value})


class Reports(unittest.TestCase):
    cfg = {"theorem_names": ["Proof.endpoint"], "solution_module": "Solution"}

    def test_lean_axioms(self):
        with patch.object(p, "run", return_value="'Proof.endpoint' depends on axioms: [propext,\n Quot.sound]"):
            self.assertEqual(p.axioms("lean", self.cfg)["Proof.endpoint"], ["Quot.sound", "propext"])
        for text in ["", "'Proof.endpoint' depends on axioms: [sorryAx]",
                     "'Proof.endpoint' depends on axioms: [Lean.ofReduceBool]"]:
            with self.subTest(text=text), patch.object(p, "run", return_value=text), self.assertRaises(ValueError):
                p.axioms("lean", self.cfg)

    def test_comparator_must_check_requested_targets_and_every_step(self):
        report = {k: {"judgement": "success"} for k in p.STEPS}
        report["config"] = self.cfg | {"definition_names": None}
        report["kernel_reports"] = {"Lean default": {"judgement": "success"}}
        data = {"version": "test", "report": report, "judgement": "accepted", "sandboxed": False}
        self.assertEqual(p.verdict(data, self.cfg, True, "test")["Lean default"], "success")
        explicit = copy.deepcopy(data)
        explicit["report"]["config"]["definition_names"] = []
        p.verdict(explicit, self.cfg | {"definition_names": []}, True, "test")
        with self.assertRaises(ValueError):
            p.verdict(explicit, self.cfg, True, "test")
        with self.assertRaises(ValueError):
            p.verdict(data, self.cfg | {"definition_names": []}, True, "test")
        with self.assertRaises(ValueError):
            p.verdict(data, self.cfg, False, "test")
        with self.assertRaises(ValueError):
            p.verdict(data, {"theorem_names": ["Other"]}, True, "test")
        for step in (*p.STEPS, "kernel"):
            modified = copy.deepcopy(data)
            status = (modified["report"]["kernel_reports"]["Lean default"] if step == "kernel"
                      else modified["report"][step])
            status["judgement"] = "failure"
            with self.subTest(step=step), self.assertRaises(ValueError):
                p.verdict(modified, self.cfg, True, "test")


if __name__ == "__main__":
    unittest.main()
