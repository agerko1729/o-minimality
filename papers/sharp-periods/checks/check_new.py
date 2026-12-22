"""Tests for period constructions and the real oval, Python 3.8+.

These finite examples use exact arithmetic and the Python standard library.
"""
from fractions import Fraction as F
from math import comb
from period_bounds import affine, example, formula, hierarchy_capped, oval_components, oval_pfaffian

def pol(a):
    t=list(map(F,a))
    while t and not t[-1]:t.pop()
    return t
def scale(a,n):
    return pol(x*n for x in a)
def add(a,b):
    t=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): t[i]+=x
    for i,x in enumerate(b): t[i]+=x
    return pol(t)
def mul(a,b):
    t=[F(0)]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b): t[i+j]+=x*y
    return pol(t)
def der(a):
    return pol(i*a[i] for i in range(1,len(a)))
def mon(i):
    return pol([0]*i+[1])


def test_lift_rank():
    """Equation (4.4). Admissibility does not imply full row rank."""
    # m=1, q=2, d=2. The target has 2*(k+1)=14 rows, k=6.
    # Fields V=x*b and rates c0,c1 use monomials through degree k-d=4.
    def rank(roof):
        floor = pol([1, 0, -1])
        basis = {}
        def add_column(a, b):
            v = a + [F(0)]*(7-len(a)) + b + [F(0)]*(7-len(b))
            for i, w in sorted(basis.items()):
                v = [x-v[i]*y for x, y in zip(v, w)]
            if any(v):
                i = next(i for i, z in enumerate(v) if z)
                basis[i] = [z/v[i] for z in v]
        for j in range(5):
            add_column(mul(mon(j), floor), [])
            add_column([], mul(mon(j), roof))
            field = scale(mon(j+1), -1)
            add_column(mul(field, der(floor)), mul(field, der(roof)))
        return len(basis)

    # Both roofs are strictly above 1-x² on |x|≤2. Both lower
    # sign regions are (-1,1). For a constant roof its last two
    # coefficient directions are missing from the image.
    assert rank(pol([2, 0, 1])) == 14
    assert rank(pol([2])) == 12
    print("Admissible lift matrices of ranks 14 and 12 checked.")


def test_legendre():
    """Check all five Euler equations of Proposition 2.3 through z^32."""
    size = 33
    x = [0, F(2, 3)]  # x = 2z/3
    w = [F(2, 3)**j for j in range(size)]
    # Divide f, B, L and M by K(0). Start from the binomial coefficients
    # of K(x)/K(0), independently of the differential equations.
    f = [F(comb(2*j, j), 4**j)**2 * w[j] for j in range(size)]

    def product(p, q):
        return pol(mul(p, q)[:size])

    def euler(p):
        return pol(j*c for j, c in enumerate(p))

    # a*f^2 = w, with constant coefficient one in f^2.
    square = product(f, f)
    a = []
    for j in range(size):
        a.append(w[j] - sum(square[j-i]*a[i] for i in range(j)))
    B = euler(f)
    xw = product(x, w)
    assert euler(w) == product(xw, w)
    assert euler(B) == product(xw, add(scale(f, F(1, 4)), B))
    # The equations hold for any additive constant in H.
    for constant in (F(0), F(-5, 2)):
        H = [constant] + [a[j]/j for j in range(1, size)]
        L = product(f, H)
        M = add(product(B, H), product(f, a))
        assert euler(L) == add(M, scale(f, -1))
        last = product(xw, add(scale(L, F(1, 4)), M))
        assert euler(M) == add(last, scale(B, -1))
        assert euler(M) != add(last, B)
    print("Legendre Euler equations agree through degree 32 for two constants of integration.")

    # In the logistic coordinate d/du = (1-x) z d/dz. Solve s*f = df/du
    # coefficient by coefficient, independently of the Riccati equation.
    rest = add([1], scale(x, -1))
    df = product(rest, B)
    s = []
    for j in range(size):
        s.append(df[j] - sum(s[i]*f[j-i] for i in range(j)))
    ds = product(rest, euler(s))
    linear = scale(product(x, rest), F(1, 4))
    assert ds == add(linear, scale(product(s, s), -1))
    assert ds != add(linear, product(s, s))
    assert oval_pfaffian(5, 0) == 11
    assert oval_pfaffian(5, 2) == 2358251
    for d in range(1, 6):
        for r in range(1, 6):
            n, length, alpha = 3, 3, 2
            b1, b2, b3 = d, d+1, r
            base = min(n, length)*alpha + b1 + b2 + b3 - n + 1
            regular = 2**(length*(length-1)//2) * b1*b2*b3 * base**length
            assert oval_pfaffian(d, r) == regular + 2*d+1
    print("Legendre Riccati equation, sign control and explicit component bounds passed.")


def test_oval_curve():
    # Check the count independently by adding the omitted abscissas, critical
    # points, two per retained arc, and the intersections with the numerator.
    assert oval_components(5, 2) == 107
    for d in range(1, 31):
        assert oval_components(d, 0) == d
        for r in range(1, 31):
            arcs = r*r + (2*d-1)*r
            total = 2*d-1 + r*(r-1) + 2*arcs + r*(5*d+3*r-5)
            assert total == oval_components(d, r)
            assert max(d*r, comb(r+2, 2)-1) <= total < oval_pfaffian(d, r)

    # Q=(y-t²)²-(1+t²) has rational samples on both real branches.
    # Compare three expressions for the same scaled residual. Use ordinary
    # derivatives of the explicit branch, the tangent D in Theorem 2.4,
    # and direct implicit differentiation using the mixed partial.
    for i in range(1, 9):
        w = 1 + F(i, 8)
        t = (w - 1/w)/2
        for v in ((w + 1/w)/2, -(w + 1/w)/2):
            y, dy, ddy = t*t+v, 2*t+t/v, 2+1/v**3
            Qt, Qy = -4*t*v-2*t, 2*v
            Qtt, Qty, Qyy = 8*t*t-4*v-2, -4*t, 2
            for d in range(1, 6):
                p, dp, ddp = t**d, d*t**(d-1), d*(d-1)*t**(d-2)
                q, dq, ddq = 2-p, -dp, -ddp
                u = p*(1-p)/dp
                du = 1-2*p - u*ddp/dp
                g = y/q
                dg = (dy-dq*g)/q
                ddg = (ddy-2*dq*dg-ddq*g)/q
                direct = (du*dg + u*ddg - dp*g/4) * q**3*dp**2*Qy**3
                # D = Qy ∂t - Qt ∂y
                DQt, DQy = Qy*Qtt - Qt*Qty, Qy*Qty - Qt*Qyy
                Dq = Qy*dq
                B0 = -Qt*q - y*Dq
                DB0 = -DQt*q - y*(DQy*dq + Qy**2*ddq)
                N, T = p*(1-p)*B0, dp*Qy
                DN = (1-2*p)*dp*Qy*B0 + p*(1-p)*DB0
                DT = ddp*Qy**2 + dp*DQy
                tangent = DN*T*q - N*(DT*q + 2*T*Dq) - dp*y*Qy*T**2*q**2/4
                H = p*(1-p)*dp
                J = (1-2*p)*dp**2 - p*(1-p)*ddp
                A, B = q*q*H, q*q*J-2*q*dq*H
                C = (2*dq*dq-q*ddq)*H-q*dq*J-q*q*dp**3/4
                implicit = (-A*(Qtt*Qy**2-2*Qty*Qt*Qy+Qyy*Qt**2)
                            - B*Qt*Qy**2 + C*y*Qy**3)
                assert implicit == tangent == direct
                assert implicit - 4*A*Qty*Qt*Qy != direct
    print("Oval degree counts and 80 exact comparisons on a quartic passed.")


def test_oval_interpolation():
    """Full rank of t^a K(t)^b for a+b <= r in the first binom(r+2,2) columns."""
    # Normalize K by its nonzero constant term. Its rational coefficients
    # have power-of-two denominators. Invertible elimination modulo this
    # odd prime witnesses independence over Q, hence over R.
    prime, limit = 1000003, 15
    n = comb(limit+2, 2)
    K = [comb(2*j, j)**2 * pow(16, -j, prime) % prime for j in range(n)]
    powers = [[1]+[0]*(n-1)]
    basis = {}
    for r in range(limit+1):
        if r:
            last = powers[-1]
            powers.append([sum(last[h]*K[j-h] for h in range(j+1)) % prime
                           for j in range(n)])
        for b in range(r+1):
            a = r-b
            row = [0]*a + powers[b][:n-a]
            for i, v in sorted(basis.items()):
                mult = row[i]
                if mult:
                    row = [(x-mult*y) % prime for x, y in zip(row, v)]
            pivot = next(i for i, x in enumerate(row) if x)
            inverse = pow(row[pivot], -1, prime)
            basis[pivot] = [x*inverse % prime for x in row]
        assert set(basis) == set(range(comb(r+2, 2)))
    print("Elliptic graph monomials have full Taylor rank for degrees 0 to 15.")


def test_arithmetic():
    assert hierarchy_capped(0,2,1<<90)==2**81
    assert affine(1,2,3,1,1,20,2,7)==(26873856,72,8,1)
    assert formula(6,2,2,1)==('iterate(L[0],630,1048582)','(iterate(L[0],630,1048582)+3)*(iterate(L[0],630,1048582)+4)**(1000**5)',2)
    assert formula(*affine(1,2,3,1,1,20,2,7))[0]=='iterate(L[0],630,27922432)'
    assert example(1)==(11,12)
    assert example(5)==(11,28)
    try:
        example(0)
    except ValueError:
        pass
    else:
        raise AssertionError("Proposition 2.3 requires a positive degree bound")
    from period_bounds import quantified
    for a,b,r in [(0,0,0),(1,1,0),(1,1,9),(2,3,100000)]:
        N=a+b+2
        f,raw,h,d=quantified(N,3,a,b,r)
        assert f=='iterate(L[0],630,%d)'%(2**20+N) and raw.count(f)==2
        assert raw.endswith("**(1000**%d)"%(a+b+r+2))
        assert h=="max(%s,%d)"%(f,a+b+r) and d==3
        if not r:assert formula(N,d,a,b)==(f,raw,d)
    s = "iterate(L[0],630,1048582)"
    assert formula(6,2,2,1,lean_bound=True)==(s,f"({s}+3)*({s}+4)**(1000**5)",2)
    assert quantified(6,2,2,1,3,lean_bound=True)==(s,f"({s}+3)*({s}+4)**(1000**8)",f"max({s},6)",2)
    assert formula(*affine(1,2,3,1,1,20,2,7),lean_bound=True)[0]=="iterate(L[0],630,27922432)"
    print("Quantified domain formula and 630-iteration bound passed.")
    # 4(A+3)(H+2) - [2+2(A+2)H] in AH,A,H,1.
    # Encode independent A, H as X, X^3 (degree in A < 3).
    A=mon(1);H=mon(3)
    q=scale(mul(add(A,[3]),add(H,[2])),4)
    rhs=add([2],scale(mul(add(A,[2]),H),2))
    assert add(q,scale(rhs,-1))==pol([22,8,0,8,2])
    # Degree bound for unions, (A+3)D - (D+A+2)=(A+2)(D-1).
    assert add(mul(add(A,[3]),H),scale(add(add(H,A),[2]),-1))==mul(add(A,[2]),add(H,[-1]))
    print("Recursion, affine budgets, Legendre example and rescaling arithmetic passed.")

if __name__=="__main__":
    test_lift_rank()
    test_legendre()
    test_oval_curve()
    test_oval_interpolation()
    test_arithmetic()
