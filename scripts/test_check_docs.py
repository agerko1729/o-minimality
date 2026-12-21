"""Check regressions from removing and misdirecting the scalar period note."""
import unittest
from scripts import check_docs as docs


class Notes(unittest.TestCase):
    def check(self, explanation):
        files = {docs.FORMAL + "PeriodTest/" + f + ".lean" for f in ("Graphs", "Domain")}
        body = ("<details>\n<summary>Test <code>PeriodTest</code></summary>\n"
                "[Lean source](../PeriodTest.lean)\n\n" + explanation + "\n</details>")
        errors = []
        docs.check_notes(files, body, "test.md", errors)
        return errors

    def test_named_link(self):
        self.assertFalse(self.check("[Graphs](../PeriodTest/Graphs.lean) defines the graphs."))
        self.assertTrue(self.check("[Graphs](../PeriodTest/Domain.lean) defines the graphs."))

    def test_empty(self):
        self.assertTrue(self.check(""))
        self.assertTrue(self.check("<!-- fill this in -->"))
        self.assertTrue(self.check("[Graphs](../PeriodTest/Graphs.lean)"))
