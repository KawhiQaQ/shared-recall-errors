"""Fixed number of replaced logical edges, with identical disorder across allocations."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,tempfile
from run import ROOT,header
def main():
    tasks=[]
    for n,d,p,a,b in [(262144,160,20,8,1),(262144,384,20,3,5),(1048576,320,24,8,1)]:
        for seed in range(24):
            for mode in ["regular","half","quarter"]:
                tasks.append((n,d,p,p,a,b,n,117821+seed,1,mode))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"recall"
        subprocess.run(["c++","-O3","-std=c++17",str(ROOT/"numerics/recall.cpp"),"-o",exe],check=True)
        def run(t):return subprocess.check_output([exe,*map(str,t)],text=True).strip()+","+t[-1]+"\n"
        with ThreadPoolExecutor(4) as pool,(ROOT/"results/budget.csv").open("w") as f:
            print(header+",mode",file=f)
            f.writelines(pool.map(run,tasks))
    print(len(tasks))
if __name__=="__main__":main()
