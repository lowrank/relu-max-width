import sys, numpy as np, sympy as sp
from fractions import Fraction
from maxnet import pairs
from verify import verify
d=int(sys.argv[1]); tag=sys.argv[2]
F=np.load(f"milp_{d}_{tag}.npy"); c=[Fraction(x).limit_denominator(10**6) for x in np.load(f"milpc_{d}_{tag}.npy")]
ok,Lsol=verify(d,F,c); assert ok
P=pairs(d); nP=len(P)
Lvec=[Fraction(str(Lsol[i])) for i in range(nP+d)]
used=sorted({i for f in F for i in np.nonzero(f)[0]} | {i for i in range(nP) if Lvec[i]!=0})
used=[i for i in used if P[i][0]!=P[i][1]]
# function = hinge part + linear part, with m_ab = x_b + relu(x_a - x_b)
def decomp(coef_pairs, coef_x):
    h={i:Fraction(0) for i in used}; lin=[Fraction(0)]*d
    for i,cf in coef_pairs.items():
        a,b=P[i]
        if a==b: lin[a]+=cf
        else: h[i]+=cf; lin[b]+=cf
    for a,cf in enumerate(coef_x): lin[a]+=cf
    return h,lin
gates=[]
for f in F: gates.append(decomp({i:Fraction(int(f[i])) for i in np.nonzero(f)[0]},[0]*d))
# L' = L - sum c_k F_k   (since |F| = 2 relu(F) - F)
Lp={i:Lvec[i] for i in range(nP) if Lvec[i]!=0}
for f,ck in zip(F,c):
    for i in np.nonzero(f)[0]: Lp[i]=Lp.get(i,0)-ck*int(f[i])
hL,linL=decomp(Lp,Lvec[nP:])
# linear span needed
Lin=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in g[1]] for g in gates+[(hL,linL)]])
basis=Lin.rowspace(); r=len(basis)
B=sp.Matrix.vstack(*basis)                      # r x d
w1=len(used)+2*r
# first layer: relu(x_a-x_b) for used pairs, relu(+-u) for basis u
W1=[]; 
for i in used:
    a,b=P[i]; row=[0]*d; row[a]=1; row[b]=-1; W1.append(row)
for u in basis: W1.append(list(u)); W1.append(list(-u))
W1=np.array(W1,dtype=float)
def second_row(h,lin):
    coeffs=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in lin]])
    # express lin in basis: lin = t B
    t=sp.symbols("t0:%d"%r); sol=sp.solve(list(sp.Matrix([t]).T.T*B-coeffs),t,dict=True)[0] if r else {}
    row=[float(h[i]) for i in used]
    for j in range(r): row+= [float(sol[t[j]]), -float(sol[t[j]])]
    return row
W2=[second_row(*g) for g in gates]
rl=second_row(hL,linL); W2+= [rl,[-x for x in rl]]
W2=np.array(W2); w3=np.array([2*float(ck) for ck in c]+[1,-1])
relu=lambda z:np.maximum(z,0)
X=np.random.default_rng(0).normal(size=(200000,d)); X=np.vstack([X,np.random.default_rng(1).integers(-2,3,(50000,d))])
out=relu(relu(X@W1.T)@W2.T)@w3
print(f"d={d}: widths (w1,w2)=({W1.shape[0]},{W2.shape[0]}), zero biases, max error {np.abs(out-X.max(1)).max():.2e} on {len(X)} points")
np.savez(f"net_{d}_{tag}.npz",W1=W1,W2=W2,w3=w3)
