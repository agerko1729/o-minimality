"""Exercise the build driver and rejection paths without compiling the papers."""
from contextlib import chdir, redirect_stdout
from io import StringIO, BytesIO
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import check_headlines as h


class Headlines(unittest.TestCase):
    def test_compact_part(self):
        result = StringIO()
        with chdir(h.checks.ROOT), redirect_stdout(result):
            h.main(["speissegger", "--dry-run", "--only", "compact-speissegger"])
        self.assertIn("Selected groups compact-speissegger", result.getvalue())
        self.assertNotIn("check_methods.py", result.getvalue())

    def test_dry_run(self):
        result = StringIO()
        with chdir(h.checks.ROOT), redirect_stdout(result), \
                patch.object(subprocess, "run", side_effect=AssertionError):
            h.main(["--dry-run"])
        plan = result.getvalue()
        self.assertEqual(set(h.groups("all")), h.REQUIRED.keys())
        for names in h.REQUIRED.values():
            for name in names:
                self.assertIn(name, plan)
        for cmd in ["../anc/check_methods.py", "CrossCheck/crosscheck.py",
                    "../check_sources.py --restore-helpers", "compact-speissegger --replay --expect-release",
                    "lines-speissegger --replay --expect-release", "review-sharp-periods --replay", "pfaffian --replay"]:
            self.assertIn(cmd, plan)
        self.assertNotIn("check_extensions.py periods ", plan)

    def test_require_headlines(self):
        for group, targets in h.REQUIRED.items():
            for name in targets:
                with self.subTest(name=name):
                    wrong = targets.copy()
                    wrong.pop(name)
                    with self.assertRaises(ValueError):
                        h.require_targets(group, wrong)
                    wrong[name] = "OtherStatement"
                    with self.assertRaises(ValueError):
                        h.require_targets(group, wrong)

    def test_fresh_refuses_cache(self):
        with TemporaryDirectory() as d, chdir(d):
            (Path(h.STANDALONE["sphere"]) / ".lake").mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "--fresh"):
                h.prepare(h.groups("all"), True)

    def test_stale_output(self):
        with TemporaryDirectory() as d, chdir(d), redirect_stdout(StringIO()), \
                patch.object(subprocess, "run"):
            group = "review-sharp-periods"
            manifest = h.targets(group)
            manifest.parent.mkdir(parents=True)
            manifest.write_text("SharpPeriods.theorem11 SharpPeriods.Theorem11\n", encoding="utf-8")
            Path(".lake").mkdir()
            Path(".lake/review-sharp-periods.ndjson").write_bytes(b"old proof")
            with self.assertRaisesRegex(ValueError, "No new output"):
                h.replay(group, Path(d), BytesIO())

    def test_receipt_after_success_only(self):
        def fake(cmd, **kwargs):
            if "leanexport" in cmd:
                stream = kwargs["stdout"]
                stream.write(b'{"in":1,"str":{"pre":0,"str":"DulacOmin"}}\n')
                for i, name in enumerate(h.REQUIRED["DulacOmin"], start=2):
                    node = {"in": i, "str": {"pre": 1, "str": name.split(".")[1]}}
                    theorem = {"thm": {"name": i, "value": 1}}
                    for data in (node, theorem):
                        stream.write(json.dumps(data).encode() + b"\n")
            if "leanchecker" in cmd and fail:
                raise subprocess.CalledProcessError(1, cmd)
        with TemporaryDirectory() as d, chdir(d), redirect_stdout(StringIO()), \
                patch.object(h.checks, "ROOT", Path.cwd()), \
                patch.object(h, "prepare", return_value="test"), \
                patch.object(h, "revision", return_value="test"), \
                patch.object(h.platform, "platform", return_value="test"), \
                patch.object(subprocess, "run", side_effect=fake):
            Path("docs").mkdir()
            Path("docs/targets.txt").write_text("\n".join(h.REQUIRED["DulacOmin"]), encoding="utf-8")
            fail = True
            with self.assertRaises(subprocess.CalledProcessError):
                h.main(["dulac"])
            self.assertFalse(list(Path(".lake").rglob("passed.json")))
            fail = False
            h.main(["dulac"])
            receipt, = Path(".lake").rglob("passed.json")
            data = json.loads(receipt.read_text(encoding="utf-8"))
            proof = data["results"]["DulacOmin"]["proof"]
            self.assertEqual(h.record(Path(proof["path"])), proof)
            self.assertEqual(set(data["results"]), {"DulacOmin"})


if __name__ == "__main__":
    unittest.main()
