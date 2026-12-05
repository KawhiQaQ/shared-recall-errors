"""Paired disorder bootstrap of the effect of redistributing a fixed budget."""
import csv
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.stats import norm
from analyze import exact_reference
R=Path(__file__).resolve().parents[1]
data=defaultdict(lambda: defaultdict(dict))
for r in csv.DictReader((R/'results/budget.csv').open()):
    key=tuple(int(r[k]) for k in ['n','d','p','a','b','k'])
    data[key][r['mode']][int(r['seed'])]=(2*int(r['both']),int(r['e1'])+int(r['e2']))
out=[]
for h,(key,layouts) in enumerate(data.items()):
    n,d,p,a,b,k=key;seeds=sorted(layouts['regular'])
    rng=np.random.default_rng(36894+h)
    sample=rng.integers(len(seeds),size=(10000,len(seeds)))
    for mode,mult in [('regular',1),('half',2),('quarter',4)]:
        v=np.array([layouts[mode][s] for s in seeds])
        sums=v[sample].sum(axis=1); boot=sums[:,0]/sums[:,1]
        observed=v[:,0].sum()/v[:,1].sum()
        if mult==1:ref=boot.copy();base=observed
        q,j=exact_reference(p,d,k*mult,a,b,a<b)
        finite=1-(1-j/q)/mult
        branch=b/a-1 if a<b else 1+b/a
        limit=1-(1-2*norm.sf(branch*np.sqrt(mult*k/(2*(p-1)))))/mult
        out.append([n,d,p,a,b,k,mode,len(seeds),observed,*np.quantile(boot,[.025,.975]),finite,limit,
                    observed-base,*np.quantile(boot-ref,[.025,.975])])
with (R/'results/budget-summary.csv').open('w') as f:
    w=csv.writer(f);w.writerow('n d p a b k mode samples dice lo hi finite limit difference diff_lo diff_hi'.split());w.writerows(out)
for r in out:print(r[0],r[1],r[6],*[round(x,4) for x in r[8:]])
