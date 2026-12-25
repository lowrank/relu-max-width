import sys, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from symnet import *

def run_milp(d, kind, kinds="24", tl=280, M=2.0, allowed=None):
    t0=time.time()
    G=group(d,kind); F=dictionary(d,kinds,allowed); orbits=form_orbits(d,F,G)
    Lorb=L_orbits(d,G); reps=chamber_reps(d,G); A,b=build(d,orbits,Lorb,reps)
    nO,nL=len(orbits),len(Lorb); sizes=np.array([len(o) for o in orbits],float)
    print(f"d={d} G={kind} kinds={kinds} orbits={nO} rows={A.shape[0]} build {time.time()-t0:.1f}s",flush=True)
    # vars: cp(nO) cm(nO) z(nO) L(nL)
    Aeq=sparse.hstack([A[:,:nO],-A[:,:nO],sparse.csr_matrix((A.shape[0],nO)),A[:,nO:]])
    I=sparse.identity(nO)
    Aub=sparse.hstack([I,I,-M*I,sparse.csr_matrix((nO,nL))])
    cons=[LinearConstraint(Aeq,b,b),LinearConstraint(Aub,-np.inf,0)]
    cost=np.concatenate([np.zeros(2*nO),sizes,np.zeros(nL)])
    integ=np.concatenate([np.zeros(2*nO),np.ones(nO),np.zeros(nL)])
    lb=np.concatenate([np.zeros(3*nO),-10*np.ones(nL)]); ub=np.concatenate([M*np.ones(2*nO),np.ones(nO),10*np.ones(nL)])
    res=milp(cost,constraints=cons,integrality=integ,bounds=Bounds(lb,ub),options={"time_limit":tl,"disp":False,"mip_rel_gap":0})
    if res.x is None: print("no solution",res.message); return
    x=res.x; c=x[:nO]-x[nO:2*nO]; L=x[3*nO:]
    supp=np.abs(c)>1e-7; gates=int(sizes[supp].sum())
    Fl=[];cl=[]
    for o,orb in enumerate(orbits):
        if supp[o]: Fl+=orb; cl+=[c[o]]*len(orb)
    P=pairs(d); idx={p:i for i,p in enumerate(P)}; Lf=np.zeros(len(P)+d)
    for j,orb in enumerate(Lorb):
        for (a,bb) in orb: Lf[len(P)+a if a==bb else idx[(a,bb)]]+=L[j]
    err=exact_check(d,np.array(Fl),np.array(cl),Lf)
    bound=getattr(res,"mip_dual_bound",None)
    print(f"RESULT d={d} G={kind} gates={gates} (lower bound in this dictionary/symmetry: {bound}) status={res.message} err={err:.1e} {time.time()-t0:.0f}s",flush=True)
    np.save(f"milp_{d}_{kind}_{kinds}.npy",np.array([np.array(f) for f in Fl])); np.save(f"milpc_{d}_{kind}_{kinds}.npy",np.array(cl))
    return gates
if __name__=="__main__":
    run_milp(int(sys.argv[1]),sys.argv[2],sys.argv[3] if len(sys.argv)>3 else "24",tl=float(sys.argv[4]) if len(sys.argv)>4 else 280)
