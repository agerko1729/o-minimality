"""Exact checks accompanying the audit.  Python 3, standard library only.

See Sections 2, 4 and 5 of the manuscript. The cubical and simplicial calculations
test signs on finite complexes. The chart inequalities use exact rational
interval bounds. The script does not verify o-minimality.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, prod


def sgn(x):
    return (x > 0) - (x < 0)


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def minus(x, y):
    return (x[0] - y[0], x[1] - y[1])


def solve(a, b, y):
    return (F(det(y, b), det(a, b)), F(det(a, y), det(a, b)))


EDGE_RAYS = ((1, -1), (1, -1), (1, F(3, 2)), (1, 1))
VERTEX_RAYS = ((1, 0), (1, 0), (1, 0), (1, F(3, 4)))


def square(y, edge_dir=EDGE_RAYS, vertex_dir=VERTEX_RAYS):
    """Signed densities of H(x,t)=(x,xt) plus cones. None on a wall."""
    x, u = y
    # Images of the corners and rays, in counterclockwise boundary order.
    points = ((0, 0), (1, 0), (1, 1), (0, 0))
    top = int(0 < x < 1 and 0 < u < x)
    edges = vertices = through_left = 0
    if x in (0, 1) or u == 0 or x == u:
        return None
    for i, a in enumerate(edge_dir):
        j = (i + 1) % 4
        e = minus(points[j], points[i])
        if e != (0, 0):
            t, s = solve(a, e, minus(y, points[i]))
            if t == 0 or s in (0, 1):
                return None
            if t > 0 and 0 < s < 1:
                edges += sgn(det(a, e))
        # A collapsed edge has zero terminal density. Its flags still matter.
        for v, incidence in ((i, -1), (j, 1)):
            b = vertex_dir[v]
            t, s = solve(a, b, minus(y, points[v]))
            if t == 0 or s == 0:
                return None
            if t > 0 and s > 0:
                value = incidence * sgn(det(a, b))
                vertices += value
                if i == 3:
                    through_left += value
    return top, edges, vertices, through_left


def test_square():
    test = square((F(5, 8), F(1, 4)))
    assert test == (1, 0, -1, -1), test
    count = failures = 0
    for ix in range(-12, 44):
        for iy in range(-16, 37):
            y = (F(ix, 17), F(iy, 19))
            row = square(y)
            if row is None:
                continue
            top, edges, vertices, dropped = row
            assert top + edges + vertices == 0, (y, row)
            failures += top + edges + vertices - dropped != 0
            count += 1
    assert failures > 0
    print(f"Square at (5/8, 1/4) gives {test[:3]}.")
    print(f"Square identity holds at {count} grid points outside walls.")
    print(f"Pruning flags through the collapsed edge fails at {failures} of them.")


def test_square_with_palette():
    """The two flags through the left side contribute a negative sector."""
    # Positive rescaling of a ray has no effect on a signed density.
    e1 = ((1, 0), (4, 1))
    edges = (e1[1], e1[0], e1[0], e1[0])
    vertices = ((6, 1), (6, 1), (6, 1), (3, 1))

    def clears(a, b, c):
        norm2_a = sum(x*x for x in a)
        norm2_b = sum(x*x for x in b)
        return det(a, b)**2 >= c**2 * norm2_a * norm2_b

    # The left tangent image is zero. All others are lines.
    for a, tangent in zip(edges[:3], ((1, 0), (0, 1), (-1, -1))):
        assert clears(a, tangent, F(1, 64))
    for a in vertices:
        for b in e1:
            assert clears(a, b, F(1, 96))

    count = failures = outside = 0
    for ix in range(-12, 44):
        for iy in range(-16, 37):
            x, u = F(ix, 17), F(iy, 19)
            row = square((x, u), edges, vertices)
            if row is None:
                continue
            top, edge, vertex, dropped = row
            assert top + edge + vertex == 0, (x, u, row)
            assert dropped == -int(x > 0 and x/6 < u < x/3), (x, u, row)
            failures += dropped != 0
            outside += dropped != 0 and x > 1
            count += 1
    assert 0 < outside < failures < count
    print(f"With the Section 2 directions the identity holds at {count} points.")
    print(f"Pruning fails at {failures} points, including {outside} beyond x=1.")


def simplex(s):
    if len(s) > 1:
        for i in range(len(s)):
            yield s[:i] + s[i+1:], (-1) ** i


def cube(s):
    # -1 is a free coordinate. Orient by free coordinates in increasing order.
    j = 0
    for i, v in enumerate(s):
        if v != -1:
            continue
        for endpoint in (0, 1):
            face = s[:i] + (endpoint,) + s[i+1:]
            yield face, (-1) ** j * (2 * endpoint - 1)
        j += 1


def test_boundary(top, boundary, scaled):
    """Collect coefficients by ordered rays and terminal integration domain.

    Rays are indexed by faces. This calculates every compactly relevant
    boundary term. With scaled=True conjugate the incidence matrix by a
    diagonal matrix with signed powers of two, keeping all entries integral.
    """
    coeff = defaultdict(int)
    count = 0

    def change(parent, child):
        d = sum(parent) - sum(child)
        return (1 if d % 2 == 0 else -1) * 2**(2 + sum(parent) % 2 - sum(child) % 2)

    def walk(s, rays, weight):
        nonlocal count
        count += 1
        j = len(rays)
        for i in range(j):
            key = (rays[:i] + rays[i+1:], s)
            coeff[key] += (-1) ** (i + 1) * weight
        for face, a in boundary(s):
            b = weight * a * (change(s, face) if scaled else 1)
            coeff[rays, face] += (-1) ** j * b
            walk(face, rays + (face,), b)

    walk(top, (), 1)
    assert all(v == 0 for v in coeff.values())
    return count


def test_complexes():
    count = 0
    for scaled in (False, True):
        for k in range(1, 7):
            count += test_boundary(tuple(range(k+1)), simplex, scaled)
        for k in range(1, 6):
            count += test_boundary((-1,)*k, cube, scaled)
    print(f"Formal boundaries cancel over {count} flags in 22 finite tests.")


def test_directions():
    count = 0
    for k in (1, 2, 3):
        h = 1
        for _ in range(k):
            M = (k-1)*h + 1
            c = F(1, 2*k*2**k*(2*M)**(k*(k-1)//2))
            ts = [F(i, 2*M) for i in range(M)]
            norms2 = {t: sum(t**(2*j) for j in range(k)) for t in ts}
            assert all(u < 4 for u in norms2.values())
            for rows in combinations(ts, k):
                determinant = prod(b-a for a, b in combinations(rows, 2))
                assert determinant**2 >= (2*k*c)**2 * prod(norms2[r] for r in rows)
                count += 1
            h *= M
    print(f"Normalized determinant bound holds for {count} subsets in dimensions 1 to 3.")


def test_intervals():
    # Maximal b allowed. All lower bounds here hold on 0 < b <= 1/10.
    bmax = F(1, 10)
    L = 1+bmax/8
    assert L*bmax/10 < 1
    assert F(4, 11) - L*bmax/10 > F(1, 3)   # e < 11/4
    assert 1-(1+2*bmax)*L/10 > 0
    # Numerator of (1+4b) - (1+3b) Lambda / (1-Lambda b/10),
    # divided by b, is positive using the coefficient bounds below.
    slope = F(31, 40) - F(63, 80)*bmax - F(1, 20)*bmax**2
    assert slope == F(2783, 4000)
    assert 1-2*L/10 > 0
    assert F(4*(2+6), 128) == F(1, 4)
    print("Rational clearance bounds hold on the full parameter interval.")


def test_radius_format():
    """The two length-zero ceilings in Binyamini (18) are separate."""
    inner, outer, delta = F(11, 10), F(3, 2), F(9, 10)
    extended = (delta * inner, outer / delta)
    assert extended == (F(99, 100), F(5, 3))
    assert extended[0] < inner < outer < extended[1]
    assert 2 + ceil(inner) + ceil(outer) == 6
    assert 2 + sum(map(ceil, extended)) == 5
    print("The annulus with integer radius costs has format 6 before extension and 5 after.")


if __name__ == "__main__":
    test_square()
    test_square_with_palette()
    test_complexes()
    test_directions()
    test_intervals()
    test_radius_format()
