"""Cross-check disjoint projected cube unions and their complements."""
import argparse
import random
import tempfile
from pathlib import Path
from stress_shared import generate, columns, expected
from test_incremental import run

def check(binary, path, seed):
    n,valid,_,source=generate(seed)
    path.write_text(source)
    _,cols=columns(n)
    def read(z):
        a,b,c=z
        return int(a.split('/')[0]),int(c.split('/')[0])*(-1 if b=="-" else 1)
    lines=source.splitlines()
    shown=list(map(int,lines[1].split()[3:-1]))
    scale=read(lines[2].split()[4:-1])
    prices={int(row[3]):read(row[4:-1]) for row in (l.split() for l in lines[3:3+2*n])}
    r=random.Random(seed+1)
    checks=[]
    hidden=next((x for x in range(1,n+1) if x not in shown),n+1)
    checks.append((("union",[hidden]),"invalid query"))
    checks.append((("outside",[0]),"invalid query"))
    for j in range(20):
        cubes=[]
        for k in range(1+j%5):
            pins=[v*r.choice([-1,1]) for v in r.sample(shown,min(len(shown),1+r.randrange(4)))]
            if pins and (j+k)%4==0:
                pins.append(pins[0] if j%2 else -pins[0])
            cubes.append(pins)
        if j%5==1:
            cubes.append(cubes[0])
        if j%7==0:
            cubes.append([])
        live=0
        tokens=[]
        for i,cube in enumerate(cubes):
            if i:
                tokens.append("|")
            tokens.extend(cube)
            matching=valid
            for x in cube:
                matching &= cols[x]
            live |= matching
        checks.append((("union",tokens),expected(live,shown,prices,scale)))
        checks.append((("outside",tokens),expected(valid ^ live,shown,prices,scale)))
    out=run(binary,path,[job for job,_ in checks])
    for (job,want),got in zip(checks,out):
        assert got==want,(seed,job,want,got)
    return len(checks)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--binary",default=".lake/build/bin/direct")
    p.add_argument("--seed",type=int,default=142000)
    p.add_argument("--batch",type=int,default=32)
    opts=p.parse_args()
    with tempfile.TemporaryDirectory(dir=".") as d:
        path=Path(d)/"cube.cnf"
        print("passed",sum(check(opts.binary,path,opts.seed+j) for j in range(opts.batch)))
