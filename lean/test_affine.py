"""Independent enumeration of XOR families with visible residual clauses."""
from itertools import product
import random, subprocess, tempfile
from pathlib import Path
rng = random.Random(20261229)
def case(k):
    n = rng.randint(2,10)
    vs = list(range(1,n+1))
    seen = rng.sample(vs,rng.randint(0,n))
    clauses = []
    for _ in range(rng.randint(1,7)):
        support = rng.sample(vs,rng.randint(1,min(5,n)))
        parity = rng.randrange(2)
        for bits in product([0,1],repeat=len(support)):
            if sum(bits)%2!=parity:
                row=[-v if b else v for b,v in zip(bits,support)]
                rng.shuffle(row)
                clauses.append(row)
                if rng.randrange(5)==0: clauses.append(row[::-1])
    if seen:
        for _ in range(rng.randrange(5)):
            clauses.append([v*rng.choice([-1,1]) for v in rng.sample(seen,rng.randint(1,len(seen)))])
    rng.shuffle(clauses)
    count=0
    mask=sum(1<<v for v in seen)
    keys=set()
    for a in range(0,2**(n+1),2):
        if all(any(bool(a & (1<<abs(x)))==(x>0) for x in c) for c in clauses):
            count+=1
            keys.add(a&mask)
    src = f"p cnf {n} {len(clauses)}\nc p show "+" ".join(map(str,seen))+" 0\n"
    src+="".join(" ".join(map(str,c))+" 0\n" for c in clauses)
    return src, f"models {count} projections {len(keys)} real {len(keys)} imag 0"
with tempfile.TemporaryDirectory(dir=".") as d:
    jobs=[]
    wants=[]
    for k in range(1024):
        p=Path(d)/f"{k}.cnf"
        source,want=case(k)
        p.write_text(source)
        jobs.append(f"{p} 200000000 affine\n")
        wants.append(want)
    out=subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input="".join(jobs)).splitlines()
    assert len(out)==len(wants)
    for k,(a,b) in enumerate(zip(out,wants)):
        assert a==b,(k,a,b,(Path(d)/f"{k}.cnf").read_text())
    print(len(out),"enumerated parity systems passed")
