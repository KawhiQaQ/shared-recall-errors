"""CPU experiments. Each seed represents a fresh pair of independent pattern banks."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess, tempfile
ROOT=Path(__file__).resolve().parents[1]
header="n,d,p,k,a,b,banks,seed,origin,e1,e2,both,raw1,raw2,rawboth,dis1,dis2,targeterr,rivalerr,sweeps1,sweeps2,flips1,flips2"
def main():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("grid",choices=["routing","switch","scaling","rare","weak","large"])
    parser.add_argument("--workers",type=int,default=4)
    args=parser.parse_args()
    tasks=[]
    if args.grid=="routing":
        for n,d,p,reps in [(16384,64,12,32),(32768,128,24,24)]:
            for k in [0,1,p//4,p//2,p,2*p,d]:
                for banks in [1,32,n]:
                    for a,b,origin in [(1,2,1),(5,1,1)]:
                        for seed in range(reps):
                            tasks.append((n,d,p,k,a,b,banks,20197+seed,origin))
    elif args.grid=="switch":
        for n,d,p in [(4096,48,8),(16384,64,12),(32768,128,24)]:
            for a in [2,4,5,6,7,8,9,10,11,12,15,20,30]:
                for seed in range(10):
                    for origin in [0,1,2]:
                        tasks.append((n,d,p,0,a,10,n,39197+seed,origin))
    elif args.grid=="scaling":
        for n,d,p in [(8192,48,8),(32768,96,16),(131072,192,32)]:
            for k in [0,p//2,p,2*p]:
                for a,b,origin in [(1,2,1),(5,1,1)]:
                    for seed in range(12):
                        tasks.append((n,d,p,k,a,b,n,50197+seed,origin))
    elif args.grid=="weak":
        for d,p in [(96,24),(192,24),(384,24),(768,24),(1536,24),(3072,24)]:
            for a in [45,50,55,60,65,70,75,80,85,90,95,100,105,110]:
                for seed in range(8):
                    tasks.append((65536,d,p,0,a,100,65536,80197+seed,1))
    elif args.grid=="large":
        for n,d,p,a,b in [(524288,512,20,13,20),(1048576,768,24,13,20),
                           (1048576,320,24,8,1)]:
            for k in [0,p//2,p,2*p,d]:
                for seed in range(12):
                    tasks.append((n,d,p,k,a,b,n,90197+seed,1))
    else:
        for n,d,p,reps in [(131072,128,20,12),(131072,160,20,12),(262144,192,20,10)]:
            for k in [0,p//2,p,2*p]:
                for a,b,origin in [(11,20,1),(8,1,1)]:
                    for seed in range(reps):
                        tasks.append((n,d,p,k,a,b,n,70197+seed,origin))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"recall"
        subprocess.run(["c++","-O3","-std=c++17",str(ROOT/"numerics/recall.cpp"),"-o",exe],check=True)
        def run(task):
            return subprocess.check_output([exe,*map(str,task)],text=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool, (ROOT/f"results/{args.grid}.csv").open("w") as out:
            print(header,file=out)
            for i,line in enumerate(pool.map(run,tasks)):
                out.write(line)
                if i%50==0: out.flush()
    print(args.grid,len(tasks),flush=True)
if __name__=="__main__": main()
