"""Population and update-order controls, matched within seed."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,tempfile
from run import ROOT,header
def main():
    tasks=[]
    for n,d,p,banks in [(32768,128,16,1),(32768,128,16,64),(16384,64,12,16384)]:
        for k in [0,p//2,p,2*p]:
            for a,b in [(1,2),(8,1)]:
                for seed in range(16):
                    for mode in ["random","random-cyclic"]:
                        tasks.append((n,d,p,k,a,b,banks,106229+seed,1,mode))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"recall"
        subprocess.run(["c++","-O3","-std=c++17",str(ROOT/"numerics/recall.cpp"),"-o",exe],check=True)
        def run(t):
            vals=subprocess.check_output([exe,*map(str,t)],text=True).strip()
            return vals+","+t[-1]+"\n"
        with ThreadPoolExecutor(4) as pool,(ROOT/"results/controls.csv").open("w") as f:
            print(header+",mode",file=f)
            f.writelines(pool.map(run,tasks))
    print(len(tasks))
if __name__=="__main__":main()
