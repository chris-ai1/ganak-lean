"""Exact shared-guard subtraction with signed prices and hidden witnesses."""
from stress_shared import models,expected,price
from pathlib import Path
import tempfile,random,subprocess
rng=random.Random(606606)
with tempfile.TemporaryDirectory(dir=".") as scratch:
    jobs=[]
    wants=[]
    for j in range(512):
        n=rng.randint(6,11)
        vs=list(range(1,n+1))
        flip=lambda v: rng.choice([-v,v])
        guard=[flip(1),flip(2)]
        rows=[guard+[flip(3),flip(4)],guard+[flip(5),flip(6)]]
        rows+=[[flip(v) for v in rng.sample(vs,rng.randint(1,3))] for _ in range(j%10)]
        if j%7==0:rows.append(guard[::-1])
        shown=vs[:2]+[v for v in vs[2:] if rng.randrange(2)]
        prices={x:(rng.randint(-3,4),rng.randint(-2,3)) for v in vs for x in (v,-v)}
        scale=(rng.randrange(-3,3),rng.randrange(-2,3))
        data=f"p cnf {n} {len(rows)}\nc p show "+" ".join(map(str,shown))+" 0\n"
        data+=f"c MUST MULTIPLY BY {price(scale)} 0\n"
        data+="".join(f"c p weight {x} {price(p)} 0\n" for x,p in prices.items())
        data+="".join(" ".join(map(str,c))+" 0\n" for c in rows)
        p=Path(scratch)/f"{j}.cnf"
        p.write_text(data)
        jobs.append(f"{p} 200000000 condition\n")
        wants.append(expected(models(n,rows),shown,prices,scale))
    p=Path(scratch)/"hidden.cnf"
    p.write_text("p cnf 6 2\nc p show 3 4 5 6 0\n1 2 3 4 0\n1 2 5 6 0\n")
    jobs.append(f"{p} 200000000 condition\n")
    wants.append("declined")
    result=subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input="".join(jobs),timeout=120).splitlines()
    assert len(result)==len(wants)
    for k,(a,b) in enumerate(zip(result,wants)): assert a==b,(k,a,b)
    print("512 signed weighted guard counts and hidden-guard decline passed")
