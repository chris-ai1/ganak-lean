"""Exhaust all 4,096 binary formulas on three variables and 8 projections."""
from itertools import combinations,product
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,sys
clauses=[(x*a,y*b) for x,y in combinations(range(1,4),2) for a,b in product([-1,1],repeat=2)]
start,end=map(int,sys.argv[1:] or (0,4096))
assert 0<=start<end<=4096
passed=0
with TemporaryDirectory(dir=".") as scratch:
    for first in range(start,end,64):
        jobs=[]
        want=[]
        for i in range(first,min(end,first+64)):
            rows=[c for j,c in enumerate(clauses) if (i>>j)&1]
            models=[m for m in range(8) if all(any(bool(m&(1<<(abs(x)-1)))==(x>0) for x in c) for c in rows)]
            body="".join(f"{a} {b} 0\n" for a,b in rows)
            for mask in range(8):
                visible=[str(i+1) for i in range(3) if (mask>>i)&1]
                n=len(set(m&mask for m in models))
                p=Path(scratch)/f"{len(want)}.cnf"
                p.write_text(f"p cnf 3 {len(rows)}\nc p show "+" ".join(visible)+" 0\n"+body)
                jobs.append(f"{p} 200000000 blocked\n")
                want.append(f"models {len(models)} projections {n} real {n} imag 0")
        out=subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input="".join(jobs)).splitlines()
        assert len(want)==len(out)
        for k,(a,b) in enumerate(zip(want,out)):
            assert a==b,(first+k//8,k%8,a,b)
        passed+=len(want)
        if passed%4096==0 or first+64>=end:
            print("Blocked-clause checks passed",passed,flush=True)
