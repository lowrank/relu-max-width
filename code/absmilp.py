# Exact (within dictionary) test: max_d(x) = h(x) + sum_k s_k |g_k(x)| on sample points,
# h, g_k homogeneous R1 with hinge directions from dictionary D, s_k = +-1.
# Infeasible on samples  => no such representation with this dictionary (and coef bounds).
import sys, itertools, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse

def dictionary(d, kind):
    U=[]
    for v in itertools.product([-1,0,1],repeat=d):
        v=np.array(v)
        if not v.any(): continue
        if v[np.nonzero(v)[0][0]]<0: continue   # one of +-v
        if kind=="diff" and not (v.sum()==0 and np.abs(v).sum()==2): continue
        if kind=="zs" and v.sum()!=0: continue   # all sum-zero +-1 vectors
        U.append(v)
    return np.array(U,float)

def features(X,U):  # linear (d) + |<u,x>| (len U)
    return np.hstack([X,np.abs(X@U.T)])

def samples(d,N,rng):
    X=rng.standard_normal((N,d))
    # add tie points: random point then force ties of 2 or 3 coordinates at max/middle/min
    T=[]
    for _ in range(N):
        x=rng.standard_normal(d); S=rng.choice(d,rng.integers(2,4),replace=False)
        x[S]=x[S[0]] + 1e-9*0
        T.append(x)
    X=np.vstack([X,np.array(T)])
    return X/np.linalg.norm(X,axis=1,keepdims=True)

def solve(d,m,signs,X,U,B=4.0,tl=600):
    F=features(X,U); N,p=F.shape; y=X.max(1); M=2*B*np.abs(F).sum(1).max()
    # vars: h(p), g_k(p) each, t_k(N), z_k(N)
    nv=p+m*p+2*m*N
    def gi(k): return p+k*p
    def ti(k): return p+m*p+k*N
    def zi(k): return p+m*p+m*N+k*N
    rows=[];lo=[];hi=[]
    Fs=sparse.csr_matrix(F); I=sparse.identity(N,format='csr')
    blocks=[]
    # equality: F h + sum s_k t_k = y
    A=[Fs]+[sparse.csr_matrix((N,p))]*m+[signs[k]*I for k in range(m)]+[sparse.csr_matrix((N,N))]*m
    blocks.append((sparse.hstack(A),y,y))
    Z=sparse.csr_matrix((N,p)); ZN=sparse.csr_matrix((N,N))
    for k in range(m):
        def row(Fg,tc,zc):
            A=[Z]+[Fg if j==k else Z for j in range(m)]+[tc if j==k else ZN for j in range(m)]+[zc if j==k else ZN for j in range(m)]
            return sparse.hstack(A)
        # t - g >= 0 ; t + g >= 0 ; t - g - M z <= 0 ; t + g + M z <= M
        blocks.append((row(-Fs,I,ZN),np.zeros(N),np.full(N,np.inf)))
        blocks.append((row(Fs,I,ZN),np.zeros(N),np.full(N,np.inf)))
        blocks.append((row(-Fs,I,-M*I),np.full(N,-np.inf),np.zeros(N)))
        blocks.append((row(Fs,I,M*I),np.full(N,-np.inf),np.full(N,M)))
    cons=[LinearConstraint(b[0],b[1],b[2]) for b in blocks]
    lb=np.concatenate([-B*np.ones(p+m*p),np.zeros(2*m*N)])
    ub=np.concatenate([B*np.ones(p+m*p),np.full(m*N,np.inf),np.ones(m*N)])
    integ=np.concatenate([np.zeros(p+m*p+m*N),np.ones(m*N)])
    res=milp(np.zeros(nv),constraints=cons,integrality=integ,bounds=Bounds(lb,ub),options={"time_limit":tl,"disp":False})
    return res,p

def check(d,m,signs,sol,p,U,rng,n=200000):
    X=rng.standard_normal((n,d)); F=features(X,U)
    h=sol[:p]; val=F@h
    for k in range(m): val+=signs[k]*np.abs(F@sol[p+k*p:p+(k+1)*p])
    err=np.abs(val-X.max(1))/np.linalg.norm(X,axis=1)
    return err.max(), X[np.argsort(-err)[:200]]

if __name__=="__main__":
    d,m,kind=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    N=int(sys.argv[4]) if len(sys.argv)>4 else 150
    tl=float(sys.argv[5]) if len(sys.argv)>5 else 600
    rng=np.random.default_rng(0); U=dictionary(d,kind)
    print(f"d={d} m={m} dict={kind} |U|={len(U)}",flush=True)
    for signs in set(tuple(sorted(s)) for s in itertools.product([1,-1],repeat=m)):
        X=samples(d,N,rng)
        for it in range(8):
            t0=time.time(); res,p=solve(d,m,signs,X,U,tl=tl)
            if res.x is None:
                print(f"  signs={signs} N={len(X)}: {res.message} ({time.time()-t0:.0f}s)",flush=True); break
            e,bad=check(d,m,signs,res.x,p,U,rng)
            print(f"  signs={signs} N={len(X)}: feasible on samples, true maxerr {e:.2e} ({time.time()-t0:.0f}s)",flush=True)
            if e<1e-7: print("  FOUND"); np.save(f"abs_{d}_{m}_{kind}.npy",res.x); break
            X=np.vstack([X,bad/np.linalg.norm(bad,axis=1,keepdims=True)])
