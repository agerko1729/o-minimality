"""Check the moment estimates and examples printed in the period paper."""
import argparse
from math import comb
from pathlib import Path
import re

from period_bounds import LEAN_ITERATES


def require(test, reason):
    if not test:
        raise ValueError(reason)


MOMENTS = [
    ("integer system", (17,)),
    ("discrete chart data", (17, 53, 30)),
    ("common scale", (100, 19)),
    ("logarithmic charts", (119, 32)),
    ("dense weighted graph", (151, 72)),
    ("admissible graph", (223, 2)),
    ("general integral", (223, 29)),
    ("charted pair", (5, 245, 252, 40)),
    ("charted diagram", (5, 44, 289, 252, 40)),
]
MOMENT_ROW = re.compile(r"^\\text\{([^}]+)\}\s*&\s*([\d+]+)\s*&\s*(\d+)", re.M)


def moment_examples():
    """Arithmetic printed in the marked-log example and the two principal bounds."""
    m, d, q = 2, 16, 6
    k = (m + q) * d
    n, r = q * comb(m + d, m), comb(m + k, m)
    a = m + k - d
    return [
        r"F_\Psi,\ F_\Omega&\le U_{%d}(N)" % LEAN_ITERATES,
        r"U_j(N)=L_0^{\circ j}(2^{20}+N)",
        r"L_0(t)=2^{(t+1)^4}",
        r"6r^2+(9d-8)r+2d-1",
        r"3^r(1+2qr)",
        rf"{q}\binom{{{m+d}}}{{{m}}}={n}",
        rf"\binom{{{m+k}}}{{{m}}}={r}",
        rf"{q}\cdot{r}={q*r}",
        rf"{m+q}\binom{{{a}}}{{{m}}}={(m+q)*comb(a,m)}",
        r"A=U_{542}(5)",
        r"A=U_{630}(7)",
    ]


def check_moments(source):
    source = re.sub(r"(?<!\\)%.*", "", source)
    rows = [(name, tuple(map(int, expr.split("+"))), int(value))
            for name, expr, value in MOMENT_ROW.findall(source)]
    require(rows == [(name, terms, sum(terms)) for name, terms in MOMENTS],
            "iteration counts or their dependencies changed")
    require(rows[-1][2] == LEAN_ITERATES == 630, "calculator and moment bound differ")
    for expression in moment_examples():
        expected = 2 if expression in (r"6r^2+(9d-8)r+2d-1", r"3^r(1+2qr)") else 1
        require(source.count(expression) == expected, "check " + expression)
    return rows


def test_moment_mutations(source):
    changes = [m.span(3) for m in MOMENT_ROW.finditer(source)]
    for expression in moment_examples():
        changes.extend(m.span() for m in re.finditer(re.escape(expression), source))
    for a, b in changes:
        try:
            check_moments(source[:a] + "0" + source[b:])
        except ValueError:
            continue
        raise AssertionError("accepted a change to " + source[a:b])
    print("All %d deliberate errors in the current estimates rejected." % len(changes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?")
    parser.add_argument("--all", action="store_true", help="list iteration counts and their dependencies")
    parser.add_argument("--test-mutations", action="store_true",
                        help="test the checker on individually altered entries")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    file = args.source or here.parent / "paper.tex"
    source = file.read_text(encoding="utf-8")
    rows = check_moments(source)
    print("Checked moment estimates and the worked example in", file.name)
    if args.all:
        for name, terms, total in rows:
            print(name, " + ".join(map(str, terms)), "=", total)
    if args.test_mutations:
        test_moment_mutations(source)


if __name__ == "__main__":
    main()
