# For a two-hidden-layer net max_d = sum_k c_k relu(g_k), test the flattening:
# at p in P_{M,e} (pairs of M tied, e on top) with all g_k(p) != 0, s_p = 1{g_k(p)>0} and
# the wall weights obey <u_f, s_p> = 1_{f=e} for f in M, where u_f[k] = c_k * (wall weight of g_k on H_f).
import numpy as np, itertools
z=np.load('net_5_triv_24.npz'); W1,W2,c=z['W1'],z['W2'],z['w3']; d=W1.shape[1]
g=lambda X: np.maximum(X@W1.T,0)@W2.T
rng=np.random.default_rng(0)
def jump(F,q,n,eps=1e-6): return (F(q+eps*n)+F(q-eps*n)-2*F(q))/eps
pairs=list(itertools.combinations(range(d),2))
def unit(f): n=np.zeros(d); n[f[0]]=1; n[f[1]]=-1; return n/np.sqrt(2)
# u_f via generic points of H_f (g's wall weight is constant on H_f)
U={}
for f in pairs:
    q=rng.standard_normal(d); q[f[1]]=q[f[0]]
    U[f]=c*jump(lambda X: g(X[None])[0],q,unit(f))
jm=jump(lambda X: X.max(),np.array([1.,1,0,0,0]),unit((0,1))); print("jump of max at top tie:",jm)
deg=0;tot=0
for M in [m for m in itertools.combinations(pairs,2) if not set(m[0])&set(m[1])]:
    for e in M:
        for _ in range(20):
            x=rng.standard_normal(d)*0.3
            for f in M: x[f[1]]=x[f[0]]
            x[list(e)]=np.abs(x).max()+1+rng.random()
            G=g(x[None])[0]; tot+=1
            if np.min(np.abs(G))<1e-9: deg+=1; continue
            s=(G>0).astype(float)
            vals=[U[f]@s/jm for f in M]
            assert np.allclose(vals,[1.0*(f==e) for f in M],atol=1e-5),(M,e,vals)
print(f"test points: {tot}, degenerate (some g_k(p)=0): {deg}; all nondegenerate points satisfy <u_f,s_p>=1_(f=e)")
print("rank of [u_f] over all 10 pairs:",np.linalg.matrix_rank(np.array([U[f] for f in pairs]),tol=1e-6))

# refine: term k is harmful at p only if g_k(p)=0 but g_k is not identically 0 near p
harm=0;tot=0;byM={}
for M in [m for m in itertools.combinations(pairs,2) if not set(m[0])&set(m[1])]:
    for e in M:
        for _ in range(20):
            x=rng.standard_normal(d)*0.3
            for f in M: x[f[1]]=x[f[0]]
            x[list(e)]=np.abs(x).max()+1+rng.random()
            G=g(x[None])[0]; tot+=1
            ball=g(x+1e-4*rng.standard_normal((400,d)))
            bad=[k for k in range(len(G)) if abs(G[k])<1e-9 and np.abs(ball[:,k]).max()>1e-9]
            if bad: harm+=1; byM.setdefault((M,e),set()).update(bad)
            else:
                s=(G>1e-9).astype(float)
                vals=[U[f]@s/jm for f in M]
                assert np.allclose(vals,[1.0*(f==e) for f in M],atol=1e-5),(M,e,vals)
print(f"refined: {harm}/{tot} test points have a genuinely degenerate term")
for k,v in byM.items(): print("  ",k,"degenerate terms",sorted(v))
