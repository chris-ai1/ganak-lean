from collections import Counter
from fractions import Fraction
from functools import lru_cache
import argparse, json, random, subprocess, tempfile, time
from pathlib import Path

@lru_cache(None)
def columns(n):
    limit = (1 << (1 << n)) - 1
    cols = {}
    for j in range(n):
        low = limit // ((1 << (1<<j)) + 1)
        cols[j+1] = limit ^ low
        cols[-j-1] = low
    return limit,cols

def models(n,rows):
    live,cols = columns(n)
    for row in rows:
        satisfied = 0
        for x in row:
            satisfied |= cols[x]
        live &= satisfied
    return live

def multiply(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def expected(live,shown,prices,scale):
    full = live.bit_count()
    mask = sum(1<<(v-1) for v in set(shown))
    distinct = set()
    a=b=0
    while live:
        row = (live & -live).bit_length()-1
        live &= live-1
        key = row & mask
        if key in distinct:
            continue
        distinct.add(key)
        term = scale
        for v in sorted(set(shown)):
            term = multiply(term, prices[v if key & (1<<(v-1)) else -v])
        a += term[0]
        b += term[1]
    d = 3**(len(set(shown))+1)
    return f"models {full} projections {len(distinct)} real {Fraction(a,d)} imag {Fraction(b,d)}"

def price(z):
    x,y = z
    return f"{x}/3 {'+' if y>=0 else '-'} {abs(y)}/3i"

def generate(seed):
    r = random.Random(seed)
    n = r.randrange(5,14)
    pool = list(range(1,n+1))
    rows = []
    planted = r.randrange(1<<n) if seed%3==0 else None
    for _ in range(r.randrange(2*n,6*n)):
        candidates = pool
        if seed%5==1 and n>=8:
            candidates = pool[:n//2] if r.getrandbits(1) else pool[n//2:]
        size = r.choice([2,3,3,3,4]) if seed%4 else 3
        row = [x*r.choice([-1,1]) for x in r.sample(candidates,size)]
        if planted is not None and not any(bool(planted & (1<<(abs(x)-1)))==(x>0) for x in row):
            row[0] *= -1
        if r.randrange(30)==0:
            row.append(r.choice([row[0],-row[0]]))
        rows.append(row)
    if seed%7==1:
        rows.extend([[1,2],[-1,-2],[-2,3],[2,-3]])
    if seed%13==1:
        rows.append([1])
    shown = r.sample(pool,[0,n//3,n//2,n,n-3][seed%5])
    def weight():
        return (r.randint(-3,4),r.randint(-2,2))
    prices={x:weight() for v in pool for x in (v,-v)}
    scale=weight()
    head=[f"p cnf {n} {len(rows)}","c p show "+" ".join(map(str,shown))+" 0",
          f"c MUST MULTIPLY BY {price(scale)} 0"]
    head.extend(f"c p weight {x} {price(p)} 0" for x,p in prices.items())
    head.extend(" ".join(map(str,row))+" 0" for row in rows)
    live=models(n,rows)
    return n,live,expected(live,shown,prices,scale),"\n".join(head)+"\n"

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
                n,_,want,source=generate(seed+j)
                volume=1<<n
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
    p.add_argument("--seed",type=int,default=129000)
    p.add_argument("--batch",type=int,default=16)
    p.add_argument("--modes",default="trace,defertrace,reducetrace,live,score,search,compact,cut")
    main(p.parse_args())
