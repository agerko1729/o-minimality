"""Regression tests for the supplementary proof replay driver."""
from contextlib import chdir, redirect_stdout
import io
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch
from zipfile import ZipFile

from scripts import check_extensions as checks
from scripts import check_period_subset as subset
from scripts import check_modules


class ReplayTests(unittest.TestCase):
    # Small stream fragments for the driver. These are not Lean proofs.
    header = b'{"in":1,"str":{"pre":0,"str":"example"}}\n'
    statement = b'{"in":2,"str":{"pre":0,"str":"Claims"}}\n{"const":{"name":2,"us":[]},"ie":11}\n'
    body = b'{"thm":{"levelParams":[],"name":1,"type":11,"value":12}}\n'

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(checks, "CACHE", self.root))
        self.export = self.root / "pfaffian.ndjson"
        self.targets = self.root / "targets.txt"
        self.targets.write_text("example Claims\n", encoding="utf-8")
        self.calls = []

    def run_tool(self, args, *, check, stdout=None):
        self.assertTrue(check)
        tool = args[0]
        self.calls.append(tool)
        if tool == "leanexport":
            self.assertEqual(args[1:], ["SharpPfaffian", "--", "example"])
            stdout.write(self.header + self.statement + self.body)
        elif tool == "nanoda_bin":
            cfg = json.loads(Path(args[-1]).read_text(encoding="utf-8"))
            self.assertEqual(cfg["export_file_path"], str(self.export.resolve()))
            self.assertTrue(cfg["unpermitted_axiom_hard_error"])
            self.assertEqual(set(cfg["permitted_axioms"]), {"propext", "Classical.choice", "Quot.sound"})
        elif tool in ("leanchecker", "lean4lean"):
            self.assertEqual(args[-1], self.export)

    def check(self, run_tool, *, replay=False, three=False, expected=None):
        output = io.StringIO()
        with patch.object(subprocess, "run", side_effect=run_tool), redirect_stdout(output):
            checks.audit("pfaffian", [], self.root, self.targets, replay, three, expected)
        return output.getvalue()

    def test_release_after_kernel(self):
        self.check(self.run_tool, replay=True)
        digest = checks.export_digest(self.export)
        report = self.check(self.run_tool, replay=True, expected=digest)
        self.assertIn("Release bytes matched", report)
        with self.assertRaisesRegex(SystemExit, "Release byte mismatch"):
            self.check(self.run_tool, replay=True, expected="0" * 64)
        self.assertEqual(self.calls[-1], "leanchecker")
        with self.assertRaisesRegex(ValueError, "requires replay"):
            self.check(self.run_tool, expected=digest)

    def test_revisions_and_dry_run(self):
        groups = checks.groups_for("original-supplements")
        self.assertEqual(checks.groups_for("all"), groups)
        old = checks.expected_exports("dd852f7", ["sharp-periods"])
        current = checks.expected_exports(checks.CURRENT, groups)
        self.assertNotEqual(old["sharp-periods"], current["sharp-periods"])
        with self.assertRaisesRegex(SystemExit, "No export"):
            checks.expected_exports("dd852f7", ["review-dulac"])
        with redirect_stdout(io.StringIO()) as log, chdir(checks.ROOT):
            checks.show_plan(groups, checks.CURRENT, current)
        self.assertIn("review-dulac", log.getvalue())
        self.assertIn("Kneser standalone", log.getvalue())

    def test_example_setup(self):
        with chdir(checks.ROOT):
            group = checks.EXAMPLE
            lake, src, targets = checks.setup(group)
            self.assertTrue((src / (checks.module(group) + ".lean")).is_file())
            self.assertTrue(all(checks.read_targets(targets).values()))
            libraries = tomllib.loads(Path(lake[-1]).read_text("utf-8"))["lean_lib"]
            self.assertEqual(libraries[-1]["roots"], [checks.module(group)])
            self.assertIn("PeriodTheorem11", libraries[-2]["roots"])

    def test_audit_only(self):
        self.check(self.run_tool)
        self.assertEqual(self.calls, ["lean"])

    def test_default_replay(self):
        self.check(self.run_tool, replay=True)
        self.assertEqual(self.calls, ["lean", "leanexport", "leanchecker"])

    def test_three_kernels(self):
        output = self.check(self.run_tool, three=True)
        self.assertEqual(self.calls, ["lean", "leanexport", "leanchecker", "lean4lean", "nanoda_bin"])
        self.assertIn(checks.export_digest(self.export), output)

    def test_windows_lake_export(self):
        names = ["Example." + "x" * 28 + str(i) for i in range(790)]
        env = ["lake", "-f", "example.toml", "env"]
        with patch.object(checks.sys, "platform", "win32"), patch.object(subprocess, "run") as run:
            checks.export_targets(env, "Example", names, self.export)
        args, kwargs = run.call_args
        self.assertEqual(args[0][:len(env)], env)
        self.assertEqual(args[0][-1], "Example")
        self.assertTrue(kwargs["check"])
        self.assertEqual(json.loads(kwargs["input"]), names)
        self.assertLess(len(subprocess.list2cmdline(args[0])), 1000)

    def test_failing_kernel(self):
        def reject(args, **kw):
            self.run_tool(args, **kw)
            if args[0] == "lean4lean":
                raise subprocess.CalledProcessError(1, args)
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(reject, three=True)
        self.assertNotIn("nanoda_bin", self.calls)

    def test_changed_export(self):
        def change(args, **kw):
            self.run_tool(args, **kw)
            if args[0] == "leanchecker":
                self.export.write_bytes(self.header)
        with self.assertRaisesRegex(SystemExit, "Export changed"):
            self.check(change, replay=True)

    def test_missing_body(self):
        self.export.write_bytes(self.header + b'{"thm":{"name":1}}\n')
        with self.assertRaisesRegex(SystemExit, "Missing exported theorem"):
            checks.check_export(self.export, ["example"])

    def test_incorrect_exported_type(self):
        self.export.write_bytes(self.header + self.statement + self.body)
        with self.assertRaisesRegex(SystemExit, "Unexpected exported type"):
            checks.check_export(self.export, {"example": "OtherClaims"})

    def test_open_theorem_type(self):
        body = self.body.replace(b'"levelParams":[]', b'"levelParams":[1]')
        self.export.write_bytes(self.header + self.statement + body)
        with self.assertRaisesRegex(SystemExit, "Unexpected exported type"):
            checks.check_export(self.export, checks.read_targets(self.targets))

    def test_duplicate_target(self):
        self.targets.write_text("example Claims\nexample\n", encoding="utf-8")
        with self.assertRaisesRegex(SystemExit, "Repeated target"):
            self.check(self.run_tool)
        self.assertFalse(self.calls)

    def test_name_and_const_key_order(self):
        header = b' {"str": {"pre":0, "str":"example"}, "in":1}\n'
        statement = b'{"in":2,"str":{"pre":0,"str":"Claims"}}\n{"ie":11, "const":{"name":2,"us":[]}}\n'
        self.export.write_bytes(header + statement + self.body)
        checks.check_export(self.export, checks.read_targets(self.targets))

    def test_unapproved_axiom(self):
        self.export.write_bytes(self.header + self.body + b' { "axiom" : {"name":1}}\n')
        with self.assertRaisesRegex(SystemExit, "Unexpected exported axiom"):
            checks.check_export(self.export, ["example"])

    def test_review_configs(self):
        # Building a review module must leave the old configs and manifests alone.
        self.assertTrue(checks.REVIEW_ENTRIES.keys().isdisjoint(checks.ENTRIES))
        with chdir(checks.ROOT):
            for group, entry in checks.REVIEW_ENTRIES.items():
                with self.subTest(group=group):
                    lake, src, targets = checks.setup(group)
                    cfg = Path(lake[-1])
                    self.assertEqual(cfg, self.root / (group + ".toml"))
                    libs = tomllib.loads(cfg.read_text(encoding="utf-8"))["lean_lib"]
                    self.assertEqual(libs[-1]["roots"], [entry])
                    self.assertEqual(libs[-1]["srcDir"], src.as_posix())
                    self.assertTrue(libs[-1]["leanOptions"]["warningAsError"])
                    self.assertTrue((src / (entry + ".lean")).is_file())
                    self.assertTrue(checks.read_targets(targets))
                    self.assertEqual(sum(lib["name"] == "Supplement" for lib in libs),
                                     int(group == "review-sharp-periods"))

    def test_sphere_configs(self):
        with chdir(checks.ROOT):
            for group in [*checks.SPHERE_SUPPLEMENTS, "speissegger"]:
                lake, src, targets = checks.setup(group)
                libs = tomllib.loads(Path(lake[-1]).read_text(encoding="utf-8"))["lean_lib"]
                libs = {lib["name"]: lib for lib in libs}
                self.assertEqual(libs["Speissegger"]["srcDir"], "papers/speissegger/lean")
                self.assertTrue((src / (checks.module(group) + ".lean")).is_file())
                self.assertTrue(checks.read_targets(targets))
                if group in checks.SPHERE_SUPPLEMENTS:
                    self.assertTrue(all(checks.read_targets(targets).values()))
                    self.assertNotIn("DulacCharts", libs)
                    if group != checks.ORIENTATION:
                        self.assertEqual(libs["CompactFamily"]["roots"],
                                         ["CompactGraph", "CompactProof", "CompactQuestion"])
                    if group != checks.COMPACT:
                        self.assertIn("SignedQuestion", libs["LocalCyclicity"]["roots"])
                    if group in (checks.ORIENTATION, checks.LINES):
                        self.assertIn("OrientationProof", libs["Orientation"]["roots"])
                else:
                    self.assertEqual(libs["DulacCharts"]["roots"], ["AnalyticSaddle", "SaddleCheck"])

    def test_local_supplement_plans(self):
        for entry, folder in check_modules.LOCAL.items():
            with self.subTest(entry=entry):
                project, cfg, config, commands = check_modules.plan(entry)
                src = checks.ROOT / "papers" / folder
                lib = tomllib.loads(config)["lean_lib"][-1]
                self.assertEqual((project / lib["srcDir"]).resolve(), src)
                self.assertTrue(lib["leanOptions"]["warningAsError"])
                self.assertEqual(commands[0][-1], "+" + entry)
                self.assertEqual((project / commands[1][-1]).resolve(), src / "targets.txt")
                self.assertEqual((project / commands[1][-4]).resolve(), checks.ROOT / "scripts/AuditAdditions.lean")
                self.assertEqual([cmd[-1] for cmd in commands[2:]], lib["roots"])
                self.assertIn(entry, lib["roots"])
                self.assertEqual(cfg.parent, Path(".lake"))
                self.assertTrue(all("--fresh" not in cmd for cmd in commands))

    def test_mathematical_supplement_targets(self):
        for entry, name, typ in [
            ("EndpointExpansion", "DulacOmin.EndpointExpansion.verified",
             "DulacOmin.EndpointExpansion.Statement"),
            ("LeafCosts", "SharpLN.Rolle.positive", "SharpLN.Rolle.PositiveLeafCosts"),
            ("KneserFinite", "KneserFinite.verified", "KneserFinite.FiniteDepth"),
        ]:
            with self.subTest(entry=entry):
                project, _, config, commands = check_modules.plan(entry, replay=True)
                self.assertEqual(len(commands), 2)
                targets = checks.read_targets(project / commands[1][-1])
                self.assertEqual(targets[name], typ)
                if entry == "KneserFinite":
                    libs = tomllib.loads(config)["lean_lib"]
                    self.assertEqual(libs[-2]["roots"], ["Simultaneous.Height"])
                    self.assertTrue((project / libs[-2]["srcDir"] /
                                     "Simultaneous/Height.lean").is_file())

    def test_oval_replay(self):
        root, cfg, _, commands = check_modules.plan("OvalBound", replay=True)
        self.assertEqual(len(commands), 2)  # build, then audit
        targets = checks.read_targets(root / commands[1][-1])
        self.assertEqual(targets["LegendreBound.example107"], "LegendreBound.Example107")
        self.assertEqual(targets["LegendreBound.period107"], "LegendreBound.Period107")
        out = io.StringIO()
        with redirect_stdout(out):
            check_modules.replay_targets("OvalBound", root, ["lake", "-f", str(cfg), "env"],
                                         {}, dry_run=True)
        self.assertIn("leanexport OvalBound -- " + " ".join(targets), out.getvalue())
        self.assertIn("leanchecker --from-export", out.getvalue())

    def test_compact_release(self):
        group = checks.COMPACT
        # The source and all three targets are unchanged between these editions.
        # A stale private proof accounts for the entire old difference.
        current = checks.expected_exports("2026-12-22-r3", [group])
        original = checks.expected_exports("2026-12-21-r2", [group])
        self.assertEqual(current[group], "e1a8c7fa011fc19b922d31315ede6bcfd197d3dc3ec0dafb682a9ad7f121ed44")
        self.assertNotEqual(original[group], current[group])
        for name in original.keys() - {group}:
            self.assertEqual(current[name], original[name])

    def test_speissegger_submission(self):
        root = checks.ROOT / "papers" / "speissegger"
        files = [root / "main.tex", *(root / "anc").glob("*.lean"),
                 *(root / "anc").glob("*.py"), root / "anc" / "README.txt"]
        paths = {p.relative_to(root).as_posix(): p for p in files}
        paths["anc/audit/AuditAdditions.lean"] = checks.ROOT / "scripts/AuditAdditions.lean"
        for folder, _, _ in checks.SPHERE_SUPPLEMENTS.values():
            for p in [*(root / folder).glob("*.lean"), root / folder / "targets.txt"]:
                paths[f"anc/{folder}/{p.name}"] = p
        with ZipFile(root / "speissegger-arxiv.zip") as archive:
            import hashlib
            frozen = "anc/lean-sources.json"
            self.assertEqual(hashlib.sha256(archive.read(frozen)).hexdigest(), checks.SPEISSEGGER_SHA)
            self.assertCountEqual(archive.namelist(), [frozen, *paths])
            for name, p in paths.items():
                with self.subTest(file=name):
                    self.assertEqual(archive.read(name), p.read_bytes())
            with tempfile.TemporaryDirectory() as tmp:
                archive.extractall(tmp)
                anc = Path(tmp) / "anc"
                subprocess.run([sys.executable, "extract.py", "test"], cwd=anc,
                               capture_output=True, check=True)
                project = anc / "test" / "lean"
                command = [sys.executable, "../../check_sphere.py", "--dry-run"]
                plan = subprocess.check_output(command, cwd=project, text=True)
                for folder, _, entry in checks.SPHERE_SUPPLEMENTS.values():
                    for thm, prop in checks.read_targets(root / folder / "targets.txt").items():
                        self.assertIn(f"{entry}: {thm} : {prop}", plan)
                for name in ("analytic-lines/LineQuestion.lean", "cyclicity/targets.txt"):
                    path = anc / name
                    data = path.read_bytes()
                    path.write_bytes(data + b"\n")
                    bad = subprocess.run(command, cwd=project, capture_output=True, text=True)
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertIn("checksum mismatch", bad.stderr)
                    path.write_bytes(data)
        tex = (root / "main.tex").read_text(encoding="utf-8")
        abstract = tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
        meta = (root / "metadata.txt").read_text(encoding="utf-8")
        title = re.search(r"(\d+ \w+ \d{4}) [^\n]*(?:(Review edition \d+)|"
                          r"Lean \\texttt\{([a-f0-9]{7,40})\})", tex)
        self.assertIsNotNone(title)
        date, edition, short = title.groups()
        comments = meta.split("Comments\n")[1]
        self.assertIn(date, comments)
        links = re.findall(r"https://github\.com/agerko1729/o-minimality/"
                           r"(?:tree|blob)/([^/]+)/papers/speissegger", tex)
        if short:
            self.assertIn(short, comments)
            self.assertTrue(any(re.fullmatch(r"[a-f0-9]{40}", ref) and ref.startswith(short)
                                for ref in links))
        else:
            self.assertIn(f"{edition}, {date}.", comments)
            self.assertTrue(any(ref.startswith("review-") for ref in links))
        self.assertIn("python ../../check_sphere.py",
                      (root / "anc/README.txt").read_text(encoding="utf-8"))
        self.assertEqual(" ".join(abstract.replace("~", " ").split()),
                         meta.split("Abstract\n")[1].split("\n\n")[0])


class PeriodSubsetTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(chdir(checks.ROOT))
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.manifest = (subset.SOURCES / "targets.txt").read_text(encoding="utf-8")
        self.roots = subset.ROOTS.read_text(encoding="utf-8").splitlines()

    def test_membership(self):
        with redirect_stdout(io.StringIO()):
            files, _, names = subset.prepare(self.tmp)
        self.assertEqual((len(self.roots), len(files), len(names)), (135, 3261, 828))
        self.assertEqual(sum(p is not None for p in names.values()), 126)
        self.assertEqual(names["SharpPeriods.theorem11"], "SharpPeriods.Theorem11")
        full = checks.read_targets(subset.SOURCES / "targets.txt")
        omitted = full.keys() - names.keys()
        self.assertEqual(len(omitted), 19)
        self.assertTrue(all(full[name] is not None for name in omitted))
        self.assertIn("SharpPeriods.SaitoResults.verified", omitted)
        expanded = subset.expand_groups(files, names)
        self.assertEqual(len(expanded), 926)
        self.assertEqual(sum(p is not None for p in expanded.values()), 224)
        self.assertTrue(expanded.keys().isdisjoint(omitted))
        with self.assertRaisesRegex(SystemExit, "Inconsistent type"):
            subset.expand_groups(files, {"SharpPeriods.WeylKatz.verified": "Wrong"})

    def test_manifest_edits(self):
        with self.assertRaisesRegex(SystemExit, "original targets"):
            subset.select_targets(self.manifest + "\n")
        # Changing the selection without changing its size must also fail.
        with patch.object(subset, "OMITTED", subset.OMITTED ^ {817, 818}):
            with self.assertRaisesRegex(SystemExit, "selected targets"):
                subset.select_targets(self.manifest)

    def test_missing_sources(self):
        with self.assertRaisesRegex(SystemExit, "import list"):
            subset.load_sources(self.roots[1:])
        with patch.object(subset, "SOURCES", self.tmp):
            with self.assertRaisesRegex(SystemExit, "supplementary sources"):
                subset.load_sources(self.roots)

    def test_replay_plan(self):
        # Test the Lake configuration and command order without running Lean.
        with (patch.object(subprocess, "run") as run,
              patch.object(checks, "export_targets"),
              patch.object(checks, "export_digest", return_value=subset.EXPORT_SHA),
              patch.object(checks, "check_export") as check,
              patch.object(checks, "CACHE", self.tmp),
              redirect_stdout(io.StringIO())):
            names = {"example": "Claims"}
            modules = {"PeriodGeometricResults.Arithmetic": "", "PeriodGeometricResults.Bundles": ""}
            subset.replay(self.tmp, modules, self.tmp / "targets.txt", names)
            check.assert_called_once_with(self.tmp / "period-subset.ndjson", names)
            cfg = tomllib.loads((self.tmp / "review.toml").read_text(encoding="utf-8"))
            self.assertEqual(cfg["lean_lib"][-1]["roots"], [subset.ENTRY])
            calls = [c.args[0][3:5] for c in run.call_args_list]
            self.assertEqual(calls, [["build", "+" + subset.ENTRY], ["env", "lean"],
                                     ["env", "leanchecker"], ["env", "lean4lean"]])
            self.assertTrue(all(c.kwargs["check"] for c in run.call_args_list))


if __name__ == "__main__":
    unittest.main()
