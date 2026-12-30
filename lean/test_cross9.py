"""Cross-check every accepted strict answer. Time bounds affect the
number of generated cases only. Supply --count for exact replay."""
from collections import Counter
import argparse,random,json,subprocess,tempfile,time
from pathlib import Path
from test_coverage9 import priced
from test_structural6 import cnf,plain
from stress_shared import models

def problem(seed):
    r=random.Random(seed)
    n=r.randint(4,10)
    vs=list(range(1,n+1))
    rows=[]
    for j in range(r.randrange(1,3*n)):
        size=r.choice([2,2,2,3,4])
        row=[r.choice((-v,v)) for v in r.sample(vs,size)]
        if r.randrange(19)==0: row.append(r.choice([-row[0],row[0]]))
        if seed%9==0 and len(row)==4: rows.append([-x for x in row])
        if seed%7==2 and len(row)==2: rows.append(row[::-1])
        rows.append(row)
    if seed%13==0: rows.append([1])
    if seed%31==1: rows.extend([[2],[-2]])
    if seed%47==2: rows.append([])
    if seed%41==3: rows=[]
    if seed%3==0:
        shown=r.sample(vs,r.randrange(n+1))
        return priced(n,rows,shown,r)
    if seed%3==1:
        return cnf(n,rows),plain(models(n,rows).bit_count())
    # Count distinct projection keys explicitly. This includes empty projections.
    shown=r.sample(vs,r.randrange(n+1))
    meta="c p show "+" ".join(map(str,shown))+" 0\n"
    live=models(n,rows)
    full=live.bit_count()
    mask=sum(1<<(x-1) for x in shown)
    images=set()
    while live:
        m=(live&-live).bit_length()-1
        images.add(mask&m)
        live &= live-1
    k=len(images)
    return cnf(n,rows,meta),f"models {full} projections {k} real {k} imag 0"

def run(o,d):
    modes=o.modes.split(",")
    start=time.monotonic()
    hits=Counter()
    refusals=Counter()
    count=0
    while count<o.count:
        end=min(o.count,count+o.batch)
        jobs=[]
        for j in range(count,end):
            seed=o.seed+j
            path=d/f"{j-count}.cnf"
            src,want=problem(seed)
            path.write_text(src)
            for mode in modes: jobs.append((path,mode,want,seed))
        stream="".join(f"{p} {o.fuel} {mode}\n" for p,mode,_,_ in jobs)
        proc=subprocess.run([o.binary,"--batch"],text=True,capture_output=True,input=stream,timeout=240)
        lines=proc.stdout.splitlines()
        assert proc.returncode==0 and len(lines)==len(jobs) and not proc.stderr,(count,proc.returncode,len(lines),proc.stderr[:500])
        for (p,m,w,seed),got in zip(jobs,lines):
            if got=="declined" and m not in ["dispatch","harvest","auto"]:
                refusals[m]+=1
                continue
            assert got==w,(seed,m,w,got,p.read_text())
            hits[m]+=1
        count=end
        elapsed=time.monotonic()-start
        print(json.dumps(dict(seed=o.seed,inputs=count,checks=sum(hits.values()),accepted=hits,declined=refusals,seconds=round(elapsed,1))),flush=True)
        if o.seconds and elapsed>=o.seconds: break

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--seed",type=int,default=919000)
    ap.add_argument("--count",type=int,default=256)
    ap.add_argument("--seconds",type=int,default=0)
    ap.add_argument("--batch",type=int,default=64)
    ap.add_argument("--fuel",type=int,default=20000000)
    ap.add_argument("--modes",default="selectors,requests,moments,hulls,separator,quadratic,distance,anchor,transfer,words,labels,determined,cofactors,common,dispatch,harvest")
    with tempfile.TemporaryDirectory(dir=".") as d: run(ap.parse_args(),Path(d))
