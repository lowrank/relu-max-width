# Sanity checks of the germ/strata mechanism on the exact homogeneous d=5 network (16,8):
#   max_5 = sum_k c_k relu(G_k),  G_k = (W2 relu(W1 x))_k.
# Prediction: at q in L_T (top tie exactly T), #{k : G_k(q) = 0} >= mu(max_|T|)
#   (mu = 1 for |T| = 3,4 and mu >= 2 for |T| = 5), and some G_k(q) > 0 since max(q) > 0.
import numpy as np, itertools
z=np.load('net_5_triv_24.npz'); W1,W2,c=z['W1'],z['W2'],z['w3']; d=5
G=lambda x: np.maximum(W1@x,0)@W2.T
f=lambda x: c@np.maximum(G(x),0)
rng=np.random.default_rng(0)
print("check exactness at random points:",max(abs(f(x)-x.max()) for x in rng.standard_normal((2000,d))))
for s in (3,4,5):
    worst=99
    for T in itertools.combinations(range(d),s):
        for _ in range(200):
            q=rng.standard_normal(d)-3; q[list(T)]=rng.random()+0.5   # top tie exactly T, top value > 0
            g=G(q); nz=int(np.sum(np.abs(g)<1e-12)); worst=min(worst,nz)
            assert (g>1e-12).any()
    print(f"|T|={s}: min over sampled q in L_T of #(G_k(q)=0) = {worst}")
