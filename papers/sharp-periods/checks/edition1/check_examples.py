"""Exact examples for the cover construction of review edition 1."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_new import pol, scale, add, mul, der, mon
from period_bounds import formula, affine, quantified, hierarchy_capped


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

def test_bound():
    for i in range(65):
        assert hierarchy_capped(i,1,1<<90)==(1<<16)
    assert hierarchy_capped(0,2,1<<90)==2**81
    assert hierarchy_capped(1,2,1<<90)==1<<90
    assert hierarchy_capped(1,2**20+2,2**1024)==2**1024
    s="iterate(L[0],917504,1048582)"
    f,p,d=formula(6,2,2,1,elementary=True)
    assert f==s and p==f"({s}+3)*({s}+4)**(1000**5)" and d==2
    assert quantified(6,2,2,1,0,elementary=True)==(s,p,"max("+s+",3)",2)
    assert formula(*affine(1,2,3,1,1,20,2,7),elementary=True)[0]=="iterate(L[0],917504,27922432)"
    print("Edition 1 cover bounds passed.")

if __name__ == "__main__":
    test_cover()
    test_crossing_poles()
    test_lattice()
    test_slot_cells()
    test_bound()
