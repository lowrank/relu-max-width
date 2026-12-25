"""Exact verification: given forms F_k (integer vectors over pairs) and rational c_k,
check that R = max_d - sum c_k |F_k| is a one-layer function L in span{m_ab, x_a}.
On every chamber (all d! orderings) every m_ab is linear; we require (1) the |.| terms
cancel hyperplane by hyperplane inside the chamber, so R is linear there, and (2) one
global L reproduces R on all chambers (exact rational solve).  Since both sides are
continuous, agreement on all open chambers gives agreement on R^d, ties included."""
import itertools, sys, numpy as np, sympy as sp
from fractions import Fraction
from maxnet import pairs

def verify(d, F, c):
    c=[Fraction(x).limit_denominator(10**6) for x in c]
    P=pairs(d); rowsL=[]; rhs=[]
    for pi in itertools.permutations(range(d)):
        pos=[0]*d
        for k,v in enumerate(pi): pos[v]=k
        mp=[min(pos[a],pos[b]) for a,b in P]
        lin=[Fraction(0)]*d; lin[0]+=1            # max = y_0
        groups={}
        for f,ck in zip(F,c):
            v=[0]*d
            for i in np.nonzero(f)[0]: v[mp[i]]+=int(f[i])
            S=list(itertools.accumulate(v))[:-1]
            if all(s>=0 for s in S): sg=1
            elif all(s<=0 for s in S): sg=-1
            else:
                g=np.gcd.reduce([abs(s) for s in S]); n=[s//g for s in S]
                fz=next(x for x in n if x!=0)
                if fz<0: n=[-x for x in n]
                groups[tuple(n)]=groups.get(tuple(n),0)+ck*g; continue
            for j in range(d): lin[j]-=sg*ck*v[j]
        if any(val!=0 for val in groups.values()): return False,"uncancelled kink in chamber %s"%(pi,)
        # L on this chamber: coefficient vector in y-coords
        for j in range(d):
            row=[0]*(len(P)+d)
            for r,(a,b) in enumerate(P):
                if mp[r]==j: row[r]=1
            for a in range(d):
                if pos[a]==j: row[len(P)+a]=1
            rowsL.append(row); rhs.append(lin[j])
    A=sp.Matrix(rowsL); b=sp.Matrix([sp.Rational(x.numerator,x.denominator) for x in rhs])
    sol=A.gauss_jordan_solve(b)  # raises if inconsistent
    return True,sol[0].subs({s:0 for s in sol[0].free_symbols})

if __name__=="__main__":
    d=int(sys.argv[1]); tag=sys.argv[2]
    F=np.load(f"milp_{d}_{tag}.npy"); c=np.load(f"milpc_{d}_{tag}.npy")
    try:
        ok,info=verify(d,F,c)
    except ValueError as e:
        ok,info=False,"no global one-layer L: "+str(e)[:80]
    print(f"d={d} {tag}: gates={len(F)} exact={'PASS' if ok else 'FAIL'}")
    if ok:
        P=pairs(d); names=["m%d%d"%p for p in P]+["x%d"%a for a in range(d)]
        print("  L =", " + ".join(f"({info[i]}){names[i]}" for i in range(len(names)) if info[i]!=0))
    else:
        print(" ",info)
        sys.exit(1)
