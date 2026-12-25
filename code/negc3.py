# Test: is max3 + c|G| a homogeneous one-hidden-layer function, for
# G = 3|x0-x1| - 3|x0-x2| - 3|x1-x2| - 4x0 - 4x1 + 8x2 ?
# Criterion in the plane 1^perp: F'' + F on the unit circle must be antipodally symmetric.
import numpy as np
u1=np.array([1,-1,0])/np.sqrt(2); u2=np.array([1,1,-2])/np.sqrt(6)
def G(x): return 3*abs(x[0]-x[1])-3*abs(x[0]-x[2])-3*abs(x[1]-x[2])-4*x[0]-4*x[1]+8*x[2]
N=72000; th=np.arange(N)*2*np.pi/N; h=2*np.pi/N
pts=[np.cos(t)*u1+np.sin(t)*u2 for t in th]
M=np.array([max(p) for p in pts]); A=np.array([abs(G(p)) for p in pts])
def atoms(f):
    m=(np.roll(f,-1)-2*f+np.roll(f,1))/h + f*h   # mass of F''+F per cell
    return m
for c in [0.05,0.1,1/12,0.125,0.2]:
    m=atoms(M+c*A); asym=np.abs(m-np.roll(m,N//2)).sum()
    print(f"c={c:6.3f}  total |mu(t)-mu(t+pi)| = {asym:.4f}")
print("--- atoms of mu_max, mu_|G| (angle in degrees, mass), |mass|>1e-6")
for name,f in [("max",M),("|G|",A)]:
    m=atoms(f); idx=np.where(np.abs(m)>1e-6)[0]
    print(name, [(round(th[i]*180/np.pi,2), round(m[i],4)) for i in idx])
