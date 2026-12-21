"""Look up nested Lean modules and the moved README subsections."""
import unittest
from scripts import period_index as index


class PeriodIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.notes = index.notes()
        cls.files = index.sources()
        cls.base = "papers/sharp-periods/formal/"

    def test_nested(self):
        for parent, child, guide, immediate in [
            ("PeriodGeometricScalar", "Graphs", "periods", "Domain"),
            ("PeriodAdmissibleBetti", "Comparison", "hodge", "Weight"),
        ]:
            name = f"{parent}.{child}"
            self.assertEqual(
                index.module_row(name, self.files, self.notes),
                (name, f"{self.base}{parent}/{child}.lean",
                 f"{self.base}guides/{guide}.md#{parent.lower()}", f"{parent}.{immediate}"),
            )

    def test_redirects(self):
        links = index.redirects(self.notes)
        for name, note in self.notes.items():
            self.assertEqual(links[f"{self.base}{name}/README.md"], note)
        for parent, section in [
            ("PeriodVolumes", "numerical-bound-in-arbitrary-dimension"),
            ("PeriodSaitoResults", "extracting-the-curve-theorems-in-lean"),
        ]:
            self.assertEqual(links[f"{self.base}{parent}/README.md#{section}"],
                             f"{self.notes[parent]}-{section}")

    def test_full_entry(self):
        todo = ["PeriodResults"]
        seen = set()
        while todo:
            name = todo.pop()
            if name in self.files and name not in seen:
                seen.add(name)
                todo.extend(index.imports(self.files[name]))
        self.assertEqual(seen, set(self.files))


if __name__ == "__main__":
    unittest.main()
