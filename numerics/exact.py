"""Independent all-state audit of the C++ trajectories and the energy comparison."""
from pathlib import Path
import json, subprocess, tempfile
import numpy as np
R=Path(__file__).resolve().parents[1]
def reachable(values, start, n):
    seen={start}; stack=[start]
    while stack:
        x=stack.pop()
        for j in range(n):
            y=x^(1<<j)
            if values[y]<values[x] and y not in seen:
                seen.add(y);stack.append(y)
    return seen
def packed(s):
    return int(np.dot(s>0,1<<np.arange(len(s))))
def run():
    counts=dict(arrays=0,route_landscapes=0,state_energies=0,directed_flip_checks=0,
                reachable_terminal_checks=0,ground_states=0,strict_rival_traps=0)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"recall"
        subprocess.run(["c++","-O2","-std=c++17",str(R/"numerics/recall.cpp"),"-o",exe],check=True)
        for n in [8,10,12,14,16]:
            states=2*((np.arange(2**n)[:,None]>>np.arange(n))&1)-1
            neighbors=np.arange(2**n)[:,None]^(1<<np.arange(n))
            for seed in range(8):
                d=min(5,n//2);k=2;p=3+seed%3
                for a,b in [(2,5),(1,1),(3,2)]:
                    lines=subprocess.check_output([exe,*map(str,(n,d,p,k,a,b,n,6571+seed,1)),"audit"],text=True).splitlines()
                    X,A,f,f2,s,t,t2=[np.fromstring(line,dtype=np.int64,sep=" ") for line in lines[:7]]
                    X=X.reshape(n,p);A=A.reshape(n,p)
                    W=X@X.T;off=W.copy();np.fill_diagonal(off,0)
                    Q=states@X
                    for shift,field,terminal in [(0,f,t),(k,f2,t2)]:
                        pred=np.array([X[i]@A[(i+shift+np.arange(d))%n].sum(axis=0) for i in range(n)])
                        assert np.array_equal(pred,field)
                        V=-b*d*(Q*Q).sum(axis=1)-2*a*n*(states@field)
                        V2=-b*d*((states@W)*states).sum(axis=1)-2*a*n*(states@field)
                        assert np.array_equal(V,V2)
                        inc=4*states*(b*d*(states@off)+a*n*field)
                        assert np.array_equal(V[neighbors]-V[:,None],inc)
                        # Independently traverse the full DAG of legal flips from the rival.
                        idx=packed(terminal)
                        assert np.all(inc[idx]>=0) and idx in reachable(V,packed(s),n)
                        ground=(V==V.min())
                        assert np.all(inc[ground]>=0)
                        counts['route_landscapes']+=1;counts['state_energies']+=len(states)
                        counts['directed_flip_checks']+=n*len(states)
                        counts['reachable_terminal_checks']+=1;counts['ground_states']+=int(ground.sum())
                        counts['strict_rival_traps']+=int(np.all(inc[packed(s)]>0) and V[packed(s)]>V.min())
                    counts['arrays']+=1
    (R/"results/exact.json").write_text(json.dumps(counts,indent=2)+"\n")
    print(counts)
if __name__=="__main__":run()
