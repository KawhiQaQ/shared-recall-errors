"""Summaries, two-route finite reference law, bootstrap over whole disorder draws."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import csv
import numpy as np
from scipy.stats import binom, norm
from collections import defaultdict
R=Path(__file__).resolve().parents[1]

@lru_cache(None)
def exact_reference(p,d,k,a,b,rival):
    m=(p-1)*d
    shared=(p-1)*(d-k)
    unique=m-shared
    i=np.arange(shared+1)
    weights=binom.pmf(i,shared,.5)
    q=joint=0.
    signs=[1,-1] if rival else [1]
    for sign in signs:
        limit=(a*(m-sign*d)-b*d-1)//(2*a)
        conditional=binom.cdf(limit-i,unique,.5)
        q+=binom.cdf(limit,m,.5)/len(signs)
        joint+=np.dot(weights,conditional**2)/len(signs)
    return q,joint

def test_reference():
    for d in [1,2,3]:
        for k in range(d+1):
            for p in [2,3]:
                common=(d-k)*(p-1); u=k*(p-1)
                draws=np.array(list(product([-1,1],repeat=common+2*u)),dtype=int)
                s=draws[:,:common].sum(axis=1); x=s+draws[:,common:common+u].sum(axis=1);y=s+draws[:,common+u:].sum(axis=1)
                for a,b in [(1,2),(1,1),(3,2)]:
                    for rival in [False,True]:
                        signs=[1,-1] if rival else [1]
                        q=j=0.
                        for sign in signs:
                            fx=b*d+a*(sign*d+x)<0
                            fy=b*d+a*(sign*d+y)<0
                            q+=fx.mean()/len(signs);j+=np.mean(fx&fy)/len(signs)
                        assert np.allclose((q,j),exact_reference(p,d,k,a,b,rival),atol=2e-14,rtol=0)

def safe(x,y):
    with np.errstate(divide='ignore',invalid='ignore'):
        return np.where(y>0,x/np.maximum(y,1),np.nan)

def summarize():
    groups=defaultdict(list)
    for grid in ['routing','switch','scaling','rare','weak','large','controls']:
        with (R/f'results/{grid}.csv').open() as f:
            for inp in csv.DictReader(f):
                mode=inp.pop('mode','regular')
                r={k:int(v) for k,v in inp.items()}
                key=(grid,mode,*[r[x] for x in ['n','d','p','k','a','b','banks','origin']])
                groups[key].append(r)
    out=[]
    for idx,(key,rows) in enumerate(groups.items()):
        grid,mode,n,d,p,k,a,b,banks,origin=key
        r={k:np.array([row[k] for row in rows]) for k in rows[0]}
        e=r['e1']+r['e2'];j=2*r['both'];raw=r['raw1']+r['raw2']
        samples=len(e);rng=np.random.default_rng(8519+idx)
        boot=rng.integers(samples,size=(4000,samples))
        sims=safe(j[boot].sum(axis=1),e[boot].sum(axis=1))
        limits=np.quantile(sims[np.isfinite(sims)],[.025,.975]) if np.any(np.isfinite(sims)) else [np.nan]*2
        rival=(origin==1 and a<b)
        q,v=exact_reference(p,d,k,a,b,rival)
        coeff=(b/a-1) if rival else (b/a+1)
        pred=2*norm.cdf(-coeff*(k/(2*(p-1)))**.5)
        data=dict(zip(['grid','mode','n','d','p','k','a','b','banks','origin'],key))
        data.update(samples=samples,errors=int(e.sum()),intersection=int(r['both'].sum()),
            error_rate=e.sum()/(2*samples*n),reference_rate=raw.sum()/(2*samples*n),
            dice=float(safe(j.sum(),e.sum())),lo=limits[0],hi=limits[1],
            reference_dice=float(safe(2*r['rawboth'].sum(),raw.sum())),
            map_diff_to_reference=float(safe((r['dis1']+r['dis2']).sum(),raw.sum())),
            exact_q=q,exact_dice=v/q if q>0 else np.nan,limit_dice=pred,
            target_overlap=1-2*r['targeterr'].mean()/n,
            corrected=np.mean(r['targeterr']<=n/10),max_sweeps=max(r['sweeps1'].max(),r['sweeps2'].max()))
        out.append(data)
    with (R/'results/summary.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=out[0].keys());w.writeheader();w.writerows(out)
    return out

if __name__ == "__main__":
    test_reference()
    summarize()
