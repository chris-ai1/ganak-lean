"""Enumerate the 4096 subsets of the signed binary clauses on three variables.
Each subset receives a plain test and a priced projection with a cycling mask."""
import argparse,itertools,random,subprocess,tempfile
from collections import Counter
from pathlib import Path
from test_structural6 import cnf,plain
from test_coverage9 import priced
from stress_shared import models

def run(o,d):
    space=[[s*i,t*j] for i,j in itertools.combinations(range(1,4),2) for s,t in itertools.product((1,-1),repeat=2)]
    counts=Counter()
    total=0
    assert 0<o.count<=1<<len(space)
    for begin in range(0,o.count,64):
        jobs=[]
        for k in range(begin,min(o.count,begin+64)):
            rows=[row for i,row in enumerate(space) if (k>>i)&1]
            p=d/f"p{k%64}"
            p.write_text(cnf(3,rows))
            want=plain(models(3,rows).bit_count())
            for mode in "cofactors common quadratic separator dispatch harvest".split():
                jobs.append((k,p,mode,want))
            shown=[i+1 for i in range(3) if (k>>i)&1]
            src,expect=priced(3,rows,shown,random.Random(k+72836))
            q=d/f"w{k%64}"
            q.write_text(src)
            for mode in "determined requests selectors distance separator common dispatch harvest".split():
                jobs.append((k,q,mode,expect))
        batch="".join(f"{p} 20000000 {mode}\n" for _,p,mode,_ in jobs)
        proc=subprocess.run([o.binary,"--batch"],text=True,capture_output=True,input=batch,timeout=240)
        lines=proc.stdout.splitlines()
        assert proc.returncode==0 and not proc.stderr and len(lines)==len(jobs),(begin,proc.stderr)
        for (k,p,m,w),got in zip(jobs,lines):
            if got=="declined" and m not in ("dispatch","harvest","common","cofactors","separator"):continue
            assert got==w,(k,m,w,got,p.read_text())
            counts[m]+=1
        total+=len(jobs)
        if begin%512==0:print(begin+len(jobs)//14,"formulas checked",flush=True)
    print(o.count,"formulas,",total,"calls,",sum(counts.values()),"accepted exact answers",dict(counts))
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--count",type=int,default=4096)
    with tempfile.TemporaryDirectory(dir=".") as d: run(ap.parse_args(),Path(d))
