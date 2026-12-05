"""Deterministic Gaussian-tail quadrature and small exact tests of the integer PD oracle."""
import csv
from itertools import product
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr,erfcx
from ground import terminal,solve_fibers,energy_score,positive_definite
R=Path(__file__).resolve().parents[1]
def shared_fraction(b,alpha,c):
    u=b/np.sqrt(alpha);delta=c*alpha
    if delta==0:return 1.
    if not 0<delta<=1:raise ValueError("invalid correlation")
    normalizer=np.sqrt(2/np.pi)/(u*erfcx(u/np.sqrt(2)))
    def integrand(x):
        standardized=(-delta*u+(1-delta)*x/u)/np.sqrt(delta*(2-delta))
        return normalizer*np.exp(-x-x*x/(2*u*u))*ndtr(standardized)
    return quad(integrand,0,np.inf,epsabs=1e-13,epsrel=1e-12)[0]
def main():
    rows=[]
    for b in [7/13,1.,9/8,2.]:
        for c in [.1,.5,1.,2.,4.]:
            limit=2*ndtr(-b*np.sqrt(c/2))
            for alpha in [1e-1,1e-2,1e-3,1e-5,1e-7]:
                v=shared_fraction(b,alpha,c)
                rows.append([b,c,alpha,v,limit,abs(v-limit)])
                if alpha==1e-7:assert abs(v-limit)<2e-6
    with (R/'results/tail-quadrature.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['b','c','alpha','conditional_tail','limiting_kernel','abs_difference']);w.writerows(rows)
    rng=np.random.default_rng(16821)
    verified=branched=0
    for n in [6,8]:
        states=np.array(list(product([-1,1],repeat=n)),dtype=np.int64)
        for seed in range(30):
            p=3;d=3;a=1+seed%4;b=2
            X=rng.choice([-1,1],size=(n,p));field=rng.integers(-6,7,n)
            s,m,_=terminal(X,field,rng.choice([-1,1],size=n),d,a,b)
            ans,ok,leaves,unique=solve_fibers(X,field,s,m,d,a,b)
            assert ok
            energies=-b*d*((states@X)**2).sum(axis=1)-2*a*n*(states@field)
            assert energy_score(X,field,ans,d,a,b)==energies.min()
            assert unique==(np.sum(energies==energies.min())==1)
            branched+=leaves>1
            verified+=1
    print('Gaussian cases',len(rows),'exact ground comparisons',verified,'using branch splits',branched)
if __name__=='__main__':main()
