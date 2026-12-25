# Region-based exact search: max_d = h + s1|g1| + s2|g2| (homogeneous, hinge dirs from dictionary U).
# On each cell of the arrangement (U ∪ {x_a=x_b}) all of h,g1,g2,max are linear, so per cell:
#   state (σ1,σ2): σ_k g_k >= 0 on the cell and h + s1σ1 g1 + s2σ2 g2 = max
#   state cancel τ (only if s1=-s2): g1 = τ g2 on the cell and h = max.
# These are exactly the ways h+s1|g1|+s2|g2| can be linear on a cell.
import sys, itertools, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from absmilp import dictionary, features

class LP:
    def __init__(s): s.r=[];s.c=[];s.v=[];s.lo=[];s.hi=[]
    def add(s,co,l,u):
        n=len(s.lo)
        for c,v in co.items(): s.r.append(n);s.c.append(c);s.v.append(v)
        s.lo.append(l);s.hi.append(u)
    def near(s,co,t,b,M):   # |e - t| <= M(1-b)
        c=dict(co);c[b]=c.get(b,0)-M; s.add(c,t-M,np.inf)
        c=dict(co);c[b]=c.get(b,0)+M; s.add(c,-np.inf,t+M)
    def geq0(s,co,b,M):     # e >= -M(1-b)
        c=dict(co);c[b]=c.get(b,0)-M; s.add(c,-M,np.inf)

def solve(d,signs,groups,p,B=4.0,M=60.0,tl=600):
    states=[(a,b) for a in (1,-1) for b in (1,-1)]
    if signs[0]==-signs[1]: states+=[("c",1),("c",-1)]
    R=len(groups);S=len(states);nv=3*p+R*S
    H=lambda f:{j:f[j] for j in range(p)}
    G=lambda k,f,a:{p*(k+1)+j:a*f[j] for j in range(p)}
    L=LP()
    for r,(F,y) in enumerate(groups):
        L.add({3*p+r*S+s:1 for s in range(S)},1,1)
        for s,st in enumerate(states):
            b=3*p+r*S+s
            for f,yy in zip(F,y):
                if st[0]=="c":
                    L.near(H(f),yy,b,M)
                    e=G(0,f,1);e.update(G(1,f,-st[1])); L.near(e,0.0,b,M)
                else:
                    e=H(f)
                    for k in range(2): e.update(G(k,f,signs[k]*st[k]))
                    L.near(e,yy,b,M)
                    for k in range(2): L.geq0(G(k,f,st[k]),b,M)
    A=sparse.csr_matrix((L.v,(L.r,L.c)),shape=(len(L.lo),nv))
    lb=np.concatenate([-B*np.ones(3*p),np.zeros(R*S)]);ub=np.concatenate([B*np.ones(3*p),np.ones(R*S)])
    integ=np.concatenate([np.zeros(3*p),np.ones(R*S)])
    return milp(np.zeros(nv),constraints=[LinearConstraint(A,L.lo,L.hi)],integrality=integ,
                bounds=Bounds(lb,ub),options={"time_limit":tl,"disp":False})

def evalrep(x,p,signs,F):
    return F@x[:p]+sum(signs[k]*np.abs(F@x[p*(k+1):p*(k+2)]) for k in range(2))

if __name__=="__main__":
    d,kind=int(sys.argv[1]),sys.argv[2]; tl=float(sys.argv[3]) if len(sys.argv)>3 else 600
    rng=np.random.default_rng(1); U=dictionary(d,kind); p=d+len(U)
    diffs=np.array([np.eye(d)[a]-np.eye(d)[b] for a in range(d) for b in range(a+1,d)])
    Hyp=np.vstack([U,diffs]); Hyp=np.unique(Hyp,axis=0)
    X=rng.standard_normal((400000,d))
    S=np.sign(X@Hyp.T).astype(np.int8); keys,inv=np.unique(S,axis=0,return_inverse=True); inv=inv.ravel()
    K=d+3; groups=[]
    for r in range(len(keys)):
        idx=np.nonzero(inv==r)[0][:K]
        if len(idx)>=d: groups.append((features(X[idx],U),X[idx].max(1)))
    print(f"d={d} dict={kind} |U|={len(U)} cells found={len(keys)} used={len(groups)}",flush=True)
    for signs in [(1,1),(1,-1),(-1,-1)]:
        t0=time.time(); res=solve(d,signs,groups,p,tl=tl)
        if res.x is None: print(f"  signs={signs}: {res.message.split('(')[0]} ({time.time()-t0:.0f}s)",flush=True); continue
        Xt=rng.standard_normal((300000,d)); err=np.abs(evalrep(res.x,p,signs,features(Xt,U))-Xt.max(1)).max()
        print(f"  signs={signs}: FEASIBLE, true maxerr {err:.2e} ({time.time()-t0:.0f}s)",flush=True)
        np.save(f"reg_{d}_{kind}_{signs[0]}{signs[1]}.npy",res.x)
