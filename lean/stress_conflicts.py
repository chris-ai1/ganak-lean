"""Dense 15-19 variable planted and unconstrained 3-CNF near the threshold."""
import argparse, json, random, subprocess, tempfile, time
from collections import Counter
from pathlib import Path
from stress_shared import models,expected,price

def problem(seed):
    r=random.Random(seed)
    n=r.randrange(15,20)
    variables=list(range(1,n+1))
    plant=r.randrange(1<<n) if seed%3==0 else None
    clauses=[]
    for _ in range(r.randrange(37*n//10,47*n//10+1)):
        row=[v*r.choice([-1,1]) for v in r.sample(variables,3)]
        if plant is not None and not any(bool(plant & 1<<(abs(x)-1))==(x>0) for x in row):
            row[0]*=-1
        clauses.append(row)
    shown=r.sample(variables,[0,n//3,n//2,n,n-3][seed%5])
    def weight():
        return (r.randint(-3,4),r.randint(-2,2))
    prices={x:weight() for v in variables for x in (v,-v)}
    scale=weight()
    head=[f"p cnf {n} {len(clauses)}","c p show "+" ".join(map(str,shown))+" 0",
          f"c MUST MULTIPLY BY {price(scale)} 0"]
    head.extend(f"c p weight {x} {price(p)} 0" for x,p in prices.items())
    head.extend(" ".join(map(str,row))+" 0" for row in clauses)
    rows=models(n,clauses)
    return 1<<n,expected(rows,shown,prices,scale),"\n".join(head)+"\n"

def main(o):
    stats=Counter()
    start=time.monotonic()
    seed=o.seed
    modes=o.modes.split(',')
    with tempfile.TemporaryDirectory(dir=".") as d:
        while True:
            jobs=[]
            lines=[]
            for j in range(o.batch):
                volume,want,source=problem(seed+j)
                path=Path(d)/f"{j}.cnf"
                path.write_text(source)
                stats["assignments"]+=volume
                stats["unsat" if want.startswith("models 0 ") else "sat"]+=1
                for mode in modes:
                    jobs.append((seed+j,mode,want))
                    lines.append(f"{path} 200000000 {mode}\n")
            proc=subprocess.run([o.binary,"--batch"],text=True,capture_output=True,
                                input="".join(lines),timeout=300)
            assert not proc.returncode,(seed,proc.stderr[:500])
            out=iter(proc.stdout.splitlines())
            for key,mode,want in jobs:
                got=next(out)
                assert want==got,(key,mode,want,got)
                stats["checks"]+=1
                if mode.endswith("trace"):
                    data=next(out).split()
                    for name,v in zip(data[::2],data[1::2]):
                        if name in ("conflicts","jumps","preserved","pruned","discarded",
                                    "vivified","trimmed","learned","removed","reductions","restarts","hits"):
                            stats[mode+"_"+name]+=int(v)
            assert next(out,None) is None
            seed+=o.batch
            elapsed=time.monotonic()-start
            print(json.dumps(dict(stats,next_seed=seed,seconds=round(elapsed,2))),flush=True)
            if elapsed>=o.seconds:
                break

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--binary",default=".lake/build/bin/direct")
    p.add_argument("--seconds",type=int,default=0)
    p.add_argument("--seed",type=int,default=230000)
    p.add_argument("--batch",type=int,default=16)
    p.add_argument("--modes",default="trace,defertrace,reducetrace,live,score,search,compact,cut")
    main(p.parse_args())
