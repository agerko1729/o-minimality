"""Check citation pins in an isolated Git history, without typesetting PDFs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import check_pdfs as checks


class CitationTests(unittest.TestCase):
    tag = "review-2026-12-22-r3"
    pdf = "papers/sharp-periods/paper.pdf"
    tex = "papers/sharp-periods/paper.tex"
    proof = "papers/sharp-periods/supplement/Proof.lean"
    shared = "SharpPeriods/Legendre.lean"
    papers = {f"papers/{p}/paper.pdf": f"papers/{p}/paper.tex"
              for p in ("sharp-periods", "two", "three", "four", "five")}

    @classmethod
    def setUpClass(cls):
        cls.root = Path(cls.enterClassContext(TemporaryDirectory()))
        cls.enterClassContext(patch.object(checks, "ROOT", cls.root))

        def write(path, text):
            file = cls.root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(text.encode())

        def commit(message):
            checks.git("add", ".")
            checks.git("commit", "-qm", message)
            return checks.git("rev-parse", "HEAD").strip()

        checks.git("init", "-q")
        checks.git("config", "user.name", "Test")
        checks.git("config", "user.email", "test@example.invalid")
        checks.git("config", "commit.gpgsign", "false")
        checks.git("config", "tag.gpgsign", "false")
        checks.git("config", "core.autocrlf", "false")
        urls = [f"{checks.REPO}blob/{cls.tag}/{p}" for p in cls.papers]
        urls.append(f"{checks.REPO}tree/{cls.tag}")
        cls.original = "\n".join(f"@misc{{cite{i},\n  url = {{{url}}}\n}}\n"
                                 for i, url in enumerate(urls))
        write("CITATION.bib", cls.original)
        for path in [*cls.papers, *cls.papers.values(), cls.proof, cls.shared]:
            write(path, "base")
        commit("Base")
        checks.git("tag", cls.tag)
        write(cls.proof, "proof")
        cls.a = commit("Proof")
        write(cls.pdf, "amended")
        write(cls.tex, "amended")
        cls.b = commit("Manuscript")
        cls.bib = cls.original.replace(cls.tag, cls.b, 1)
        write("CITATION.bib", cls.bib)
        commit("Citation")

    def change(self, path, text):
        file = self.root / path
        self.addCleanup(file.write_bytes, file.read_bytes())
        file.write_bytes(text.encode())

    def test_proof_pin_is_the_manuscript_parent(self):
        proofs, urls, candidate = checks.check_citations(self.papers, candidate=True)
        self.assertIsNone(candidate)
        self.assertEqual(proofs, dict.fromkeys(self.papers, self.tag) | {self.pdf: self.a})
        self.assertIn(f"{checks.REPO}blob/{self.b}/{self.pdf}", urls)
        pinned, moving = set(), set()
        checks.repository_link(f"{checks.REPO}blob/{self.a}/{self.proof}", pinned, moving, candidate)
        self.assertEqual(pinned, {f"{self.a}:{self.proof}"})
        self.assertFalse(moving)

    def test_tag_requires_one_collective_edition(self):
        with self.assertRaisesRegex(SystemExit, "All six"):
            checks.check_citations(self.papers, tag=self.tag)
        self.change("CITATION.bib", self.original)
        with self.assertRaisesRegex(SystemExit, "differs from"):
            checks.check_citations(self.papers, tag=self.tag)
        self.change(self.pdf, "base")
        proofs, _, _ = checks.check_citations(self.papers, tag=self.tag)
        self.assertEqual(set(proofs.values()), {self.tag})

    def test_unpublished_candidate(self):
        tag = "review-2026-12-23-r4"
        self.change("CITATION.bib", self.original.replace(self.tag, tag))
        proofs, _, candidate = checks.check_citations(self.papers, candidate=True)
        self.assertEqual(candidate, tag)
        self.assertEqual(set(proofs.values()), {tag})

    def test_mixed_candidate_still_rejects_drift(self):
        for path in (self.pdf, self.tex, self.proof, self.shared, "papers/two/paper.pdf"):
            with self.subTest(path=path):
                self.change(path, "tampered")
                with self.assertRaisesRegex(SystemExit, "differ"):
                    checks.check_citations(self.papers, candidate=True)
                self.doCleanups()

    def test_other_records_must_match_tag(self):
        for key in ("cite2", "cite5"):
            with self.subTest(key=key):
                self.change("CITATION.bib", self.bib.replace(key, "changed"))
                with self.assertRaisesRegex(SystemExit, "Citation for"):
                    checks.check_citations(self.papers)

    def test_invalid_refs(self):
        for revision in ("main", self.b[:12], "review-2026-12-21-r2"):
            with self.subTest(revision=revision):
                self.change("CITATION.bib", self.bib.replace(self.b, revision))
                with self.assertRaises(SystemExit):
                    checks.check_citations(self.papers)

    def test_pdf_commit_must_survive_the_merge(self):
        detached = checks.git("commit-tree", self.b + "^{tree}", "-p", self.a,
                              "-m", "Detached").strip()
        self.change("CITATION.bib", self.bib.replace(self.b, detached))
        with self.assertRaisesRegex(SystemExit, "ancestor of HEAD"):
            checks.check_citations(self.papers)

    def test_a_revert_cannot_hide_changes_in_the_cited_commit(self):
        # If A is cited as a manuscript, its proof must agree with its parent.
        self.change("CITATION.bib", self.bib.replace(self.b, self.a))
        for path in (self.pdf, self.tex, self.proof):
            self.change(path, "base")
        with self.assertRaisesRegex(SystemExit, "Proof inputs differ"):
            checks.check_citations(self.papers)
