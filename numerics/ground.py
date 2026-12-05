"""Integer certificate for unique global optimality on macroscopic instances."""
import csv
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
def terminal(X,f,s,d,a,b,fixed=()):
    n,p=X.shape
    m=s@X
    for sweep in range(1,10000):
        flips=0
        for i in range(n):
            if i in fixed: continue
            h=b*d*(X[i]@m-p*s[i])+a*n*f[i]
            if s[i]*h<0:
                s[i]=-s[i]
                m+=2*s[i]*X[i]
                flips+=1
        if not flips: return s,m,sweep
    raise RuntimeError("no terminal state within scan budget")
def positive_definite(A):
    """Fraction-free symmetric elimination. Positive leading minors certify PD."""
    v=[[int(a) for a in row] for row in A]
    last=1
    for j in range(len(v)):
        pivot=v[j][j]
        if pivot<=0: return False
        for h in range(j+1,len(v)):
            for i in range(h,len(v)):
                num=pivot*v[h][i]-v[j][h]*v[j][i]
                value,rem=divmod(num,last)
                assert rem==0
                v[h][i]=value
        last=pivot
    return True

def certify(X,f,s,m,d,a,b,fixed=()):
    n,p=X.shape
    denom=n*b*d
    D=s*(b*d*(X@m)+a*n*f)
    free=np.ones(n,dtype=bool)
    free[list(fixed)]=False
    if not np.any(free): return True,0.
    D=D[free]
    if min(D)<=0: return False,-1
    M=2**20
    U=(M*denom+D-1)//D
    assert int(U.max())*n*p<2**62
    Xfree=X[free]
    G=Xfree.T@(U[:,None]*Xfree)
    radius=int(np.max(np.abs(G).sum(axis=1)))
    residual=n*M*np.eye(p,dtype=np.int64)-G
    return radius<n*M or positive_definite(residual),radius/(n*M)
def energy_score(X,f,s,d,a,b):
    m=X.T@s
    return -b*d*int(m@m)-2*a*len(s)*int(s@f)

def solve_fibers(X,f,s,m,d,a,b,fixed=()):
    ok,bound=certify(X,f,s,m,d,a,b,fixed)
    if ok: return s,True,1,True
    if len(fixed)>=8: return s,False,1,False
    n=len(s)
    margin=s*(b*d*(X@m)+a*n*f)
    margin[list(fixed)]=np.iinfo(np.int64).max
    j=int(np.argmin(margin))
    leaves=[]
    for sign in [-1,1]:
        t=s.copy();t[j]=sign
        t,tm,_=terminal(X,f,t,d,a,b,(*fixed,j))
        leaves.append(solve_fibers(X,f,t,tm,d,a,b,(*fixed,j)))
    left,right=leaves
    scores=[energy_score(X,f,z[0],d,a,b) for z in leaves]
    best=leaves[int(scores[1]<scores[0])]
    return best[0],left[1] and right[1],left[2]+right[2],best[3] and scores[0]!=scores[1]

def main():
    with (ROOT/"results/ground.csv").open("w") as file:
        out=csv.writer(file);out.writerow("n d p a b seed mask certified bound target_errors rival_to_target rival_to_rival direct leaves unique".split())
        for n,d,p,a,b in [(8192,64,12,2,5),(32768,128,16,1,2),(32768,96,14,8,1)]:
            for seed in range(8):
                rng=np.random.default_rng(28181+seed)
                X=(2*rng.integers(2,size=(n,p),dtype=np.int8)-1).astype(np.int64)
                Y=2*rng.integers(2,size=(n,p),dtype=np.int8)-1
                Y=Y*Y[:,[0]]
                prefix=np.vstack((np.zeros(p,dtype=np.int64),np.cumsum(np.concatenate((Y,Y[:d+p])),axis=0,dtype=np.int64)))
                for shift in [0,p]:
                    start=np.arange(n)+shift
                    f=(X*(prefix[start+d]-prefix[start])).sum(axis=1)
                    s,m,_=terminal(X,f,X[:,0].copy(),d,a,b)
                    direct,upper=certify(X,f,s,m,d,a,b)
                    if direct: cert,leaves,unique=True,1,True
                    else: s,cert,leaves,unique=solve_fibers(X,f,s,m,d,a,b)
                    rival,_,_=terminal(X,f,X[:,1].copy(),d,a,b)
                    out.writerow([n,d,p,a,b,seed,shift,int(cert),upper,np.sum(s!=X[:,0]),np.sum(rival!=X[:,0]),np.sum(rival!=X[:,1]),int(direct),leaves,int(unique)])
                file.flush()
if __name__=="__main__":main()
