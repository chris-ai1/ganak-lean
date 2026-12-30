"""Find the coordinates shared by every pair of equal-projection models."""
from pathlib import Path
import random,subprocess,tempfile,argparse
from stress_shared import models
from test_coverage9 import priced
from test_structural6 import cnf,plain

def promoted(n,rows,shown):
    relevant={abs(x) for row in rows for x in row} - set(shown)
    mask=sum(1<<(x-1) for x in shown)
    diff=0
    witnesses={}
    live=models(n,rows)
    while live:
        m=(live&-live).bit_length()-1
        diff |= m ^ witnesses.setdefault(m&mask,m)
        live &= live-1
    return sum(1 for v in relevant if not diff&(1<<(v-1)))

def run(exe,count,seed,d):
    r=random.Random(seed)
    jobs=[]
    accepted=partial=0
    for j in range(count):
        n=r.randrange(4,12)
        vs=list(range(1,n+1))
        shown=r.sample(vs,r.randrange(0,n))
        rows=[[v*r.choice([-1,1]) for v in r.sample(vs,r.randrange(2,5))] for _ in range(r.randrange(0,n*2))]
        if j%3==0:
            rows.extend([[-1,2],[-2,1]])
            shown=[1]+[x for x in shown if x>2]
        if j%7==0:
            rows=[[-1,-2,3],[1,-3],[2,-3],[-1,4]]
            shown=[1,2]
        k=promoted(n,rows,shown)
        src,want=priced(n,rows,shown,r)
        p=d/f"f{j}"
        p.write_text(src)
        jobs.append((p,200000000,want if k else "declined"))
        if k:
            accepted+=1
            if k<n-len(shown):partial+=1
            if accepted<=15:
                lines=subprocess.check_output([exe,p,"200000000","determinedtrace"],text=True,timeout=60).splitlines()
                assert len(lines)==2 and lines[0]==want and f"promoted {k} " in lines[1],(k,lines,src)
    p=d/"chain"
    rows=[]
    for j in range(1,21):
        rows.extend([[-j,j+20],[j,-j-20]])
    p.write_text(cnf(40,rows,"c p show "+" ".join(map(str,range(1,21)))+" 0\n"))
    jobs.append((p,1,"declined"))
    jobs.append((p,200000000,plain(2**20)))
    result=subprocess.check_output([exe,"--batch"],text=True,input="".join(f"{p} {k} determined\n" for p,k,_ in jobs),timeout=300)
    assert len(result.splitlines())==len(jobs)
    for (p,_,want),got in zip(jobs,result.splitlines()):
        assert got==want,(got,want,p,p.read_text())
    print(len(jobs),"checks passed,",accepted,"promotions on random cases including",partial,"partial supports")
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--count",type=int,default=256)
    ap.add_argument("--seed",type=int,default=103009)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory() as d:run(a.binary,a.count,a.seed,Path(d))
