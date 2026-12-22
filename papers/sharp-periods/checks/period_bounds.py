"""Period graph bounds from the manuscript and Lean proofs. Standard-library Python.

The output is an exact expression for a uniform bound. L[i] means the
i-th FUNCTION in the recurrence printed below. No period is evaluated.
"""
import argparse
from math import comb

# Review edition 1, cover argument (Lemma 4.5).
INDEX = 1
FIXED_ITERATES = 917504
# SharpPeriods.Realized.Conclusion and SharpPeriods.Slots.Conclusion.
LEAN_ITERATES = 630
FLOOR = 1 << 20

def hierarchy_capped(i,t,limit):
    """Return min(L_i(t),limit) without allocating integers beyond the cap."""
    if i<0 or t<1 or limit<1:raise ValueError("positive t and cap, nonnegative i required")
    # All L_i grow at least as fast as L_0 for t >= 1.
    if t>=limit or (t+1)**4 >= (limit-1).bit_length():return limit
    if i==0:return min(limit,1<<((t+1)**4))
    y=t
    for unused in range(t):
        y=hierarchy_capped(i-1,y,limit)
        if y==limit:break
    return y

def affine(h,L,dx,b,k,skeleton,dt,domain):
    if min(h,L,dx,b,k,skeleton,dt,domain)<0:raise ValueError("negative input")
    a=L*comb(h+dx,h)
    N=16*(skeleton+b+h+a+dx+k+2)**4
    D=1+domain+2*a*(dt+2)
    return N,D,a,b

def formula(N,D,a,b,*,elementary=False,lean_bound=False):
    if a<0 or b<0 or N<a+b+2 or D<1:raise ValueError("need a,b >= 0, N >= a+b+2 and D >= 1")
    if elementary and lean_bound:
        raise ValueError("choose one presentation")
    steps = FIXED_ITERATES if elementary else LEAN_ITERATES
    F = f"iterate(L[0],{steps},{FLOOR+N})"
    return F,"("+F+"+3)*("+F+"+"+str(D+2)+")**(1000**"+str(a+b+2)+")",D

def quantified(N,D,a,b,r,*,elementary=False,lean_bound=False):
    """D counts distinct polynomials after renaming. r bounds each prefix."""
    if r < 0:raise ValueError("negative number of bound variables")
    F,_,_=formula(N,D,a,b,elementary=elementary,lean_bound=lean_bound)
    H="1000**"+str(a+b+r+2)
    return F,"("+F+"+3)*("+F+"+"+str(D+2)+")**("+H+")","max("+F+","+str(a+b+r)+")",D

def example(d):
    """Legendre.graph_cost, using the five-entry chain of Proposition 2.3."""
    if d<1:raise ValueError("choose d >= 1")
    return 11,4*d+8

def oval_components(d, r):
    """Theorem 2.4. For the single real oval. LegendreOval.upper checks the conditional arithmetic."""
    if d < 1 or r < 0:
        raise ValueError("need d >= 1 and test degree r >= 0")
    return 6*r*r + (9*d - 8)*r + 2*d - 1 if r else d

def oval_pfaffian(d, r):
    """Written Pfaffian estimate for the single oval on 0 < p(t) < 1."""
    if d < 1 or r < 0:
        raise ValueError("need d >= 1 and test degree r >= 0")
    return 2*d + 1 + 8*d*(d + 1)*r*(2*d + r + 5)**3

def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="cmd",required=True)
    fields={"template":("N","D","a","b"),"quantified":("N","D","a","b","r"),"elliptic":("d",),
            "affine":("h","L","dx","b","k","skeleton","dt","domain")}
    for cmd,names in fields.items():
        q=sub.add_parser(cmd)
        if cmd == "elliptic":
            q.add_argument("--test-degree", type=int, metavar="R",
                           help="also give the explicit component bound for a test of degree R")
        else:
            bounds = q.add_mutually_exclusive_group()
            bounds.add_argument("--cover-bound", "--elementary", dest="elementary", action="store_true",
                                help="use review edition 1, Lemma 4.5 (requires its total-length bound)")
            bounds.add_argument("--lean-bound", action="store_true",
                                help=f"use {LEAN_ITERATES} iterations for the chart, diagram and integral presentations (default)")
        for n in names:q.add_argument(n,type=int)
    args=p.parse_args();v=[getattr(args,n) for n in fields[args.cmd]]
    if args.cmd=="elliptic":
        if args.d < 1 or (args.test_degree is not None and args.test_degree < 0):
            p.error("elliptic requires d >= 1 and a nonnegative test degree")
        print("Direct (format,degree) bound in both filtrations", example(args.d))
        if args.test_degree is not None:
            print("Components for the fixed oval (Theorem 2.4, geometry outside Lean) <=",
                  oval_components(args.d, args.test_degree))
            print("Alternative Pfaffian bound <=", oval_pfaffian(args.d, args.test_degree))
        return
    if args.cmd=="affine":v=affine(*v)
    print("L[0](t) = 2**((t+1)**4). L[i+1](t) = t iterations of L[i] starting at t.")
    if args.elementary:
        print("Cover argument, review edition 1. N must bound the total description length.")
    else:
        print("Theorem 1.1. Supply the chart, diagram or real integral data of section 1.1.")
    print("The calculator does not validate the presentation. iterate(f,k,t) applies f k times.")
    if args.cmd=="quantified":
        F,raw,Fnew,d=quantified(*v,elementary=args.elementary,lean_bound=args.lean_bound)
        print("Before rescaling, format <=",F,"and degree <=",raw)
        print("After rescaling, format <=",Fnew,"and degree <=",d)
        return
    print("N = %d, D = %d, a = %d, b = %d"%tuple(v))
    f,dp,d=formula(*v,elementary=args.elementary,lean_bound=args.lean_bound)
    print("Uniform format <=",f)
    print("Before rescaling, degree <=",dp)
    print("After rescaling, degree <=",d)

if __name__=="__main__":main()
