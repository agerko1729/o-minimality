"""Tests for period constructions and the real oval, Python 3.8+.

Finite tests, not a proof checker. No nonstandard dependencies.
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
def div(a,b):
    q=[]
    while len(a)>=len(b):
        c=scale(mon(len(a)-len(b)),a[-1]/b[-1])
        q=add(q,c)
        a=add(a,scale(mul(c,b),-1))
    assert a==[]
    return q
def test_cover():
    # One affine variable, no moving P_i, Q=x^6+s, s=2.
    # F has degree 8 and simple roots. At both cutoffs, compute
    # the boundary space in (4.3) by exact polynomial operations.
    P=pol([1,0,-1])
    Q=add(pol([2]),mon(6))
    G=mul(P,Q)
    def boundary(h):
        b=mul(G,h)
        c0=div(mul(b,der(P)),P)
        c1=div(mul(b,der(Q)),Q)
        ans=add(der(b), scale(add(c0,c1), F(-1,2)))
        assert ans==add(mul(G,der(h)),scale(mul(der(G),h),F(1,2)))
        return ans
    def row(f,b):
        c0=div(mul(b,der(P)),P)
        c1=div(add([1],mul(b,der(Q))),Q)
        return add(mul(b,der(f)),mul(f,add(der(b),scale(add(c0,c1),F(-1,2)))))
    # Conditions P|b*P' and Q|1+b*Q'. Also test a second lift.
    b=scale(add(mon(1),scale(mon(7),-1)),F(1,36))
    b2=add(b,mul(G,pol([2,-5,1])))
    images=[]
    m,delta=1,4
    k0=(2*m+4)*(delta+1)
    B=2*(m+1)*delta+4*delta
    for k in (k0,k0+B):
        t=k+delta-m
        base=[boundary(mon(j)) for j in range(t+2-8)]
        assert [len(col)-1 for col in base]==list(range(7,t+1))
        assert t+1-len(base)==7
        def reduce(a):
            while len(a)>7:
                v=base[len(a)-8];a=add(a,scale(v,-a[-1]/v[-1]))
            return a
        mat=[reduce(row(mon(j),b)) for j in range(7)]
        assert mat==[reduce(row(mon(j),b2)) for j in range(7)]
        images.append(mat)
        print("Degree cutoff %d, boundary rank %d, quotient dimension 7."%(t,len(base)))
    assert images[0]==images[1]
    print("All seven Gauss-Manin derivative rows agree for both lifts and both cutoffs.")

def test_lattice():
    # In a constant row lattice take nabla = z d/dz + z^{-p} J_r
    # with nilpotent Jordan matrix. Represent rows in the frame
    # e_i z^{-ip}, starting at index i=0. A word of length j
    # applied to e_0 has constant coefficients in this frame.
    for r in range(2,16):
        for p in [1,3,10,27]:
            v=[1]+[0]*(r-1)
            for j in range(r):
                assert v[j]==1 and all(x==0 for x in v[j+1:])
                v=[-i*p*x+(v[i-1] if i else 0) for i,x in enumerate(v)]
    print("56 triangular examples attain the r-1 logarithmic word bound.")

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
    # Evaluate L(y/q) via explicit derivatives and compare the implicit
    # polynomial numerator in Theorem 2.4, including its mixed partial.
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
                H = p*(1-p)*dp
                J = (1-2*p)*dp**2 - p*(1-p)*ddp
                A, B = q*q*H, q*q*J-2*q*dq*H
                C = (2*dq*dq-q*ddq)*H-q*dq*J-q*q*dp**3/4
                implicit = (-A*(Qtt*Qy**2-2*Qty*Qt*Qy+Qyy*Qt**2)
                            - B*Qt*Qy**2 + C*y*Qy**3)
                assert implicit == direct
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
    for i in range(65):
        assert hierarchy_capped(i,1,1<<90)==(1<<16)
    assert hierarchy_capped(0,2,1<<90)==2**81
    assert hierarchy_capped(1,2,1<<90)==1<<90
    assert hierarchy_capped(1,2**20+2,2**1024)==2**1024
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
    s="iterate(L[0],917504,1048582)"
    f,p,d=formula(6,2,2,1,elementary=True)
    assert f==s and p==f"({s}+3)*({s}+4)**(1000**5)" and d==2
    assert quantified(6,2,2,1,0,elementary=True)==(s,p,"max("+s+",3)",2)
    assert formula(*affine(1,2,3,1,1,20,2,7),elementary=True)[0]=="iterate(L[0],917504,27922432)"
    s = "iterate(L[0],630,1048582)"
    assert formula(6,2,2,1,lean_bound=True)==(s,f"({s}+3)*({s}+4)**(1000**5)",2)
    assert quantified(6,2,2,1,3,lean_bound=True)==(s,f"({s}+3)*({s}+4)**(1000**8)",f"max({s},6)",2)
    assert formula(*affine(1,2,3,1,1,20,2,7),lean_bound=True)[0]=="iterate(L[0],630,27922432)"
    print("Quantified domain formula and both fixed iteration bounds passed.")
    # 4(A+3)(H+2) - [2+2(A+2)H] in AH,A,H,1.
    # Encode independent A, H as X, X^3 (degree in A < 3).
    A=mon(1);H=mon(3)
    q=scale(mul(add(A,[3]),add(H,[2])),4)
    rhs=add([2],scale(mul(add(A,[2]),H),2))
    assert add(q,scale(rhs,-1))==pol([22,8,0,8,2])
    # Degree bound for union: (K+3)D - (D+K+2)=(K+2)(D-1).
    assert add(mul(add(A,[3]),H),scale(add(add(H,A),[2]),-1))==mul(add(A,[2]),add(H,[-1]))
    print("Recursion, affine budgets, Legendre example and rescaling arithmetic passed.")

def test_crossing_poles():
    """Test two transverse lines in P^2 with pole limits s, s+1, s+2."""
    def monomials(degree):
        return {(i, j) for i in range(degree + 1) for j in range(degree + 1 - i)}

    previous = set()
    for s in range(1, 26):
        # A target (i,j) means x^i y^j dx ^ dy / (xy)^(s+2).
        target = monomials(2*s + 1)
        image = set()
        # Euler sequence and Koszul relations of (X,Y,Z). On Z=1 all
        # one-forms are spanned by x^a y^b times dx, dy, x dy - y dx.
        # Every differential is zero or a scalar times one monomial.
        for i, j in monomials(2*s):
            a, b = i-s-1, j-s-1
            for coefficient, slot in (
                (-b, (i+1, j)),
                (a, (i, j+1)),
                (a+b+2, (i+1, j+1)),
            ):
                if coefficient:
                    image.add(slot)
        assert image == target - {(0, 0)}, s
        # Inclusion multiplies the numerator by xy. Even the previously
        # missing class is now a boundary.
        assert {(i+1, j+1) for i, j in previous} <= image, s
        previous = target
    print("Crossing poles give one extra class at each cutoff 1 to 25. "
          "All 24 maps in degree two vanish.")


def test_slot_cells():
    # The change x = (1-cos(pi*u))/2 conjugates 4x(1-x) to
    # min(2u, 2-2u) on [0,1]. At 1/2 the two coordinates agree.
    # Count inverse images in the u coordinate using exact fractions.
    for n in range(2,6):
        steps = 2**(n-2)
        points = {F(1,2)}
        for _ in range(steps):
            points = {v for u in points for v in (u/2, 1-u/2)}
        assert len(points)==2**steps
        for u in points:
            for _ in range(steps):
                u=min(2*u,2-2*u)
            assert u==F(1,2)
    print("Cylindrical example passed for two to five slots.")

if __name__=="__main__":
    test_cover()
    test_crossing_poles()
    test_lattice()
    test_legendre()
    test_oval_curve()
    test_oval_interpolation()
    test_slot_cells()
    test_arithmetic()
