"""Check the current moment estimates and the arithmetic of the cover argument.

Pass a TeX manuscript to check its edition. With no argument the cover
calculation uses just the arithmetic extracted from the cited edition.
These checks do not establish coverage of the constructions.
"""

import argparse
from math import comb
import re
from pathlib import Path

from period_bounds import INDEX, FLOOR, FIXED_ITERATES, LEAN_ITERATES, formula

ROW = re.compile(r"\\scrow\{([A-Z][a-z]*)\}\{([^{}]+)\}\{([0-9]+)\}")
TOKEN = re.compile(r"(?:([A-Z][a-z]*)|\[([A-Z][a-z]*)\])")
BEGIN, END = r"\begin{operations}", r"\end{operations}"
UNIT = 4096
DIRECT = {'W', 'Sign', 'Heights', 'Mesh', 'Alter', 'Types', 'Tables'}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def table_rows(source):
    inside = False
    for line in source.splitlines():
        line = line.split("%")[0].strip()
        if line == BEGIN:
            require(not inside, "nested table")
            inside = True
        elif line == END:
            require(inside, "unmatched end")
            inside = False
        elif line.startswith(r"\scrow") or (inside and line):
            match = ROW.fullmatch(line)
            require(inside and match, "unexpected table syntax: " + line)
            name, terms, rank = match.groups()
            yield name, terms.split(), int(rank)
    require(not inside, "table left open")


def trace(rows):
    levels = {}
    used = set()
    calls = brackets = choices = 0
    for name, tokens, stated in rows:
        require(name not in levels, "duplicate row " + name)
        require(tokens, "empty sequence")
        total = 0
        if name in DIRECT:
            require(tokens == ["direct"], "invalid direct row " + name)
            total = 1
        else:
            for word in tokens:
                if "/" in word:
                    require((name, word) == ("Template", "Pair/Diagram"),
                            "unknown alternatives " + word)
                    choices += 1
                costs = []
                for part in word.split("/"):
                    token = TOKEN.fullmatch(part)
                    require(token, "malformed call " + part)
                    body, batch = token.groups()
                    child = body or batch
                    require(child in levels, "unknown or forward call " + child)
                    used.add(child)
                    calls += 1
                    brackets += bool(batch)
                    costs.append(levels[child] + bool(batch))
                total += max(costs)
        require(total == stated, "{}: computed {}, printed {}".format(name, total, stated))
        levels[name] = total
    require(DIRECT <= set(levels) and choices == 1, "missing bound or choice")
    require(set(levels) - used == {"Template"}, "missing or detached rows")
    return levels, calls, brackets


def contents(source, rows):
    groups = {}
    form = re.compile(r"\\writes\{([A-Z][a-z]*)\}\{([^{}]+)\}")
    for line in source.splitlines():
        if not line.lstrip().startswith(r"\writes"):
            continue
        match = form.fullmatch(line.strip())
        require(match, "malformed writing list " + line)
        name, body = match.groups()
        require(name not in groups, "duplicate writing list " + name)
        batches = [[item.strip() for item in batch.split(",")] for batch in body.split(r"\ws")]
        for items in batches:
            require(all(re.fullmatch("[a-zA-Z -]+", x) for x in items),
                    "missing or invalid item in " + name)
        if name == "Region":
            require(batches == [["weighted graph", "universal closure", "coefficient substitution"]],
                    "close the universal graph before substituting coefficients")
        if name == "Hull":
            require(batches[3:5] == [["dual generators", "second relations"],
                                     ["double dual rows", "derivatives", "cleared systems"]],
                    "Hull must dualize twice before forming derivatives")
        groups[name] = [len(items) for items in batches]
    require(list(groups) == [n for n, xs, _ in rows if 'W' in xs], "writing lists differ from rows")
    sizes = []
    for name, tokens, _ in rows:
        require("[W]" not in tokens, "unexpected iteration of W")
        require(tokens.count("W") == len(groups.get(name, [])), "W count changed for " + name)
        sizes.extend(groups.get(name, []))
    require(sizes and max(sizes) <= 9, "item bound exceeded")
    require(9 * 5 * (4 + 5 + 4 + 5) * 4 < UNIT,
            "stage bound exceeded")
    return len(sizes), sum(sizes), max(sizes)


def iterations(source, rows):
    """Match each bracket to exactly one earlier producer in Appendix C."""
    lists = {}
    group = re.compile(r"\\ranges\{([A-Z][a-z]*)\}\{(.+)\}")
    pattern = re.compile(
        r"\\stepbound\{(\d+)\}\{(\d+)\}\{([A-Z][a-z]*)\}\{([^{}]+)\}"
    )
    for line in source.splitlines():
        line = line.split("%")[0].strip()
        if not line.startswith(r"\ranges"):
            continue
        match = group.fullmatch(line)
        require(match, "malformed iteration list: " + line)
        name, body = match.groups()
        require(name not in lists, "duplicate iteration list: " + name)
        lists[name] = []
        for item in body.split(r"\quad"):
            match = pattern.fullmatch(item.strip())
            require(match, "invalid bound for " + name)
            a, b, child, label = match.groups()
            a, b = int(a), int(b)
            require(0 < a < b and label.strip(), "no earlier producer: " + name)
            lists[name].append((a, b, child, label))
    loop_rows = [n for n, xs, _ in rows if any(x.startswith("[") for x in xs)]
    require(list(lists) == loop_rows, "iteration lists disagree with table rows")
    for name, xs, _ in rows:
        specs = lists.get(name, [])
        expected = [(i, x[1:-1]) for i, x in enumerate(xs, 1) if x.startswith("[")]
        require(expected == [(b, child) for a, b, child, label in specs],
                "wrong bracket position or body in " + name)
        for a, b, child, label in specs:
            require(xs[a-1] in {"W", "Refine", "Cover"},
                    "unexpected producer in " + name)
    return lists


def marked_log(source, rows, levels):
    """Check both cutoff dimensions and the numerical version of the schedule in §4.8."""
    require(source.count(r"\label{sec:marked-log}") == 1, "missing or repeated example")
    example = source.split(r"\label{sec:marked-log}")[1].split(r"\section{")[0]
    m, lower = 2, 5
    e = lower + m + 1
    delta = lower + e
    L = 2 * (m+1) * delta
    B = L + 4 * delta
    k0 = (2*m+4) * (delta+1)
    t = k0 + delta - m

    def M(j):
        return comb(m+j, m)

    dims = re.findall(r"^(\d+) & (\d+) & (\d+) & (\d+)", example, re.M)
    expected = [(j, M(j), lower*M(j+2) + M(j+2*e), m*M(j+1) + (lower+1)*M(j))
                for j in (t, t+B)]
    require([tuple(map(int, row)) for row in dims] == expected, "incorrect matrix dimensions")

    calls = {name: xs for name, xs, _ in rows}
    printed = re.findall(r"^ \\textsf\{(\w+)\}&([^&]+)&(\d+)", example, re.M)
    require([name for name, _, _ in printed] ==
            ["Pair", "Connection", "Solution", "Region", "Integral", "Assemble"],
            "missing example dependency")
    for name, expr, total in printed:
        terms = re.sub(r"\((\d+)\+1\)", lambda m: str(int(m[1])+1), expr)
        expected = [levels[x.strip("[]")] + x.startswith("[") for x in calls[name]]
        require(list(map(int, terms.split("+"))) == expected and int(total) == levels[name],
                "incorrect call costs in the example for " + name)
    integral = 3 + levels["Assemble"]
    charges = [UNIT * (integral + levels["Pair"]), UNIT * integral]
    require(list(map(int, re.findall(r"\$j=(\d+)\$", example))) == charges,
            "incorrect iteration counts for the two presentations")


def check(source):
    source = re.sub(r"(?<!\\)%.*", "", source)
    for line in (
        r"L_0(t)=2^{(t+1)^4}", r"L_{i+1}(t)=L_i^{\circ t}(t)",
        r"A_T=N+2+s(T) \ \le\ K(N)=", r"4+5+4+5=18",
        r"9\cdot5\cdot18\cdot4=3240<4096",
        r"2+\max(55,83)+138+1=224",
        r"224\cdot4096=917504<2^{20}",
        r"A_T\le E^{\circ917504}(t)\le E^{\circ t}(t)=L_1(t)",
    ):
        require(line in source, "missing expression " + line)
    require(source.count(r"U=E^{\circ4096}") == 2, "unit changed")
    public = re.findall(r"K\(N\)=L_(\d+)\(2\^\{20\}\+N\)", source)
    require(FLOOR == 2**20 and INDEX == 1 and public == [str(INDEX)]*2,
            "cover manuscript has inconsistent L_1(2^20+N) bounds")
    require(formula(2, 1, 0, 0)[0] == "iterate(L[0],630,1048578)", "calculator formula changed")
    require(formula(2, 1, 0, 0, elementary=True)[0] ==
            "iterate(L[0],917504,1048578)", "elementary bound changed")
    rows = list(table_rows(source))
    levels, calls, brackets = trace(rows)
    count = contents(source, rows)
    lists = iterations(source, rows)
    require(brackets == sum(map(len, lists.values())) == 19, "bracket count changed")
    require(len(rows) == 36 and calls == 140 and count == (72, 188, 9),
            "review the schedule totals")
    require([levels[c] for c in ("Pair","Diagram","Assemble","Template")] ==
            [55,83,138,224], "summary changed")
    require(levels["Template"] * UNIT == FIXED_ITERATES == 917504 < FLOOR,
            "total iterations changed")
    public_fixed = re.findall(r"L_0\^\{\\circ\s*(\d+)\}\(2\^\{20\}\+N\)", source.split(r"\subsection*{Guide to the proof}")[0])
    require(public_fixed == [str(FIXED_ITERATES)], "incorrect fixed-height bound in the introduction")
    marked_log(source, rows, levels)
    return levels, calls, brackets, count, lists


def test_mutations(text):
    """Try one error at a time in a source that already passed check()."""
    trials = 0

    def reject(a, b, s):
        nonlocal trials
        try:
            check(text[:a] + s + text[b:])
        except ValueError:
            trials += 1
            return
        raise AssertionError("accepted replacement of %s with %s" % (text[a:b], s))

    for row in re.finditer(r"^\\scrow\{\w+\}\{([^{}]+)\}\{(\d+)\}", text, re.M):
        reject(*row.span(2), str(int(row[2]) - 1))
        for token in re.finditer(r"\[(\w+)\]", row[1]):
            reject(row.start(1)+token.start(), row.start(1)+token.end(), token[1])
    for entry in re.finditer(r"\\stepbound\{(\d+)\}\{(\d+)\}", text):
        reject(*entry.span(1), entry[2])
    for row in re.finditer(r"^\\writes\{\w+\}\{([^{}]+)\}", text, re.M):
        parts = row[1].split(r"\ws")
        for i, group in enumerate(parts):
            items = group.split(",")
            for j in range(len(items)):
                shorter = parts[:]
                shorter[i] = ",".join(items[:j] + items[j+1:])
                reject(*row.span(1), r"\ws".join(shorter))
    for hit in re.finditer(r"K\(N\)=L_(1)", text):
        reject(*hit.span(1), "2")
    for word, wrong in [(r"Pair/Diagram", "Pair Diagram"), ("3240<4096", "3240<4095"),
                        ("917504<2", "917503<2"), (r"E^{\circ917504}", r"E^{\circ917503}")]:
        pos = text.index(word)
        reject(pos, pos + len(word), wrong)
    examples = [
        ("universal closure, coefficient substitution", "coefficient substitution, universal closure"),
        ("double dual rows", "single dual rows"),
        (r"L_0^{\circ 917504}", r"L_0^{\circ 17}"),
        ("123 & 7750", "123 & 7751"),
        ("253 & 32385", "253 & 32384"),
        ("22+6+78+1+2&109", "6+22+78+1+2&109"),
        ("$j=802816$", "$j=17$"),
    ]
    for original, altered in examples:
        require(text.count(original) == 1, "ambiguous mutation site for " + original)
        pos = text.index(original)
        reject(pos, pos + len(original), altered)
    require(trials == 36 + 19 + 19 + 188 + 2 + 4 + len(examples), "mutation tests missed an entry")
    print("All %d deliberate errors rejected." % trials)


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
        "K(N)=U_{%d}(N)" % LEAN_ITERATES,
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
    parser.add_argument("--all", action="store_true", help="list the unit count at every row")
    parser.add_argument("--test-mutations", action="store_true",
                        help="test the checker on individually altered entries")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    file = args.source or here.parent / "paper.tex"
    source = file.read_text(encoding="utf-8")
    if args.source is None or r"\label{eq:moments}" in source:
        rows = check_moments(source)
        print("Checked moment estimates and the worked example in", file.name)
        if args.all:
            for name, terms, total in rows:
                print(name, " + ".join(map(str, terms)), "=", total)
        if args.test_mutations:
            test_moment_mutations(source)
        if args.source:
            return
        file = here / "cover_schedule.txt"
        source = file.read_text(encoding="utf-8")
    print("Checking the separate cover calculation in", file.name)
    levels, calls, brackets, count, lists = check(source)
    if args.test_mutations:
        test_mutations(source)
    if args.all:
        print("Procedure        Units")
        for name, units in levels.items():
            print("{:16} {:5}".format(name, units))
        print("Earlier call -> independent list (positions numbered from one)")
        for name, bounds in lists.items():
            for a, b, child, label in bounds:
                print("{} {} -> {} [{}] {}".format(name, a, b, child, label))
    print("{} rows, {} call sites counting both alternatives, {} independent lists."
          .format(len(levels), calls, brackets))
    print("{} W calls, {} listed items, maximum {} items per W.".format(*count))
    print("{} units of {} iterations = {} < {}. Hierarchy index {}."
          .format(levels["Template"], UNIT, FIXED_ITERATES, FLOOR, INDEX))
    print("Checked arithmetic, list counts, selected operation labels and the marked-log example.")
    print("Coverage of the geometric construction requires proof.")


if __name__ == "__main__":
    main()
