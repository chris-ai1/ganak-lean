"""Contradictions and equivalent rewrites of exact-one networks.
Generated examples also check clauses that disappear from an incidence index."""
import argparse,subprocess,tempfile,random
from test_examples9 import cases
from pathlib import Path
from collections import Counter
from test_structural6 import cnf,plain
from test_relations9 import grid,subsets
from test_coverage9 import selectors
from stress_shared import models

def run(binary,d,ncases,fuel):
    jobs=[]
    accepted=Counter()
    def add(src,m,want):
        path=d/str(len(jobs))
        path.write_text(src)
        jobs.append((path,m,want))
    for f,trace,w in cases:
        base=(Path("../examples")/f).read_text().splitlines()
        k=next(j for j,x in enumerate(base) if x.startswith("p cnf"))
        n,m=map(int,base[k].split()[2:4])
        mode={"septrace":"separator","quadtrace":"quadratic","selectortrace":"selectors",
              "momenttrace":"moments","hulltrace":"hulls","wordtrace":"words",
              "cofactortrace":"cofactors","requesttrace":"requests","labeltrace":"labels"}.get(trace,trace[:-5])
        for extra in [["0"],["1 0","-1 0"],["1 -1 0"]]:
            for pos in [k+1,len(base)]:
                lines=base[:]
                lines[k]=f"p cnf {n} {m+len(extra)}"
                lines[pos:pos]=extra
                add("\n".join(lines)+"\n",mode,w if extra==["1 -1 0"] else plain(0))
    r=random.Random(99591)
    bases=[(8,grid(2,0,"explicit")),(8,grid(2,0,"compact")),(15,subsets(5,3)),selectors(3),
           (4,[[1,2],[3,4],[1,3],[2,4],[-1,-2],[-3,-4],[-1,-3],[-2,-4]])]
    modes="labels placement selectors requests moments hulls transfer anchor determined separator quadratic distance common cofactors dispatch harvest auto words".split()
    for j in range(ncases):
        n,source=bases[j%len(bases)]
        rows=[row[:] for row in source]
        kind=j//len(bases)%10
        if kind==0:rows.append([])
        elif kind==1:rows.extend([[1],[-1]])
        elif kind==2:rows.extend([r.choice(rows)[:] for _ in range(3)])
        elif kind==3:rows.pop(r.randrange(len(rows)))
        elif kind==4:r.choice(rows).append(1)
        elif kind==5:rows.append([r.choice((-1,1))*r.randint(1,n)])
        elif kind==6:rows.append([1,-1,2])
        elif kind==7:
            row=r.choice(rows)
            row.extend(row[:])
        elif kind==8:
            row=r.choice(rows)
            row[0]*=-1
        perm=r.sample(range(1,n+1),n)
        if r.randrange(2):perm=[v*r.choice((-1,1)) for v in perm]
        rows=[[perm[abs(v)-1]*(1 if v>0 else -1) for v in row] for row in rows]
        r.shuffle(rows)
        want=plain(models(n,rows).bit_count())
        src=cnf(n,rows)
        for method in modes:add(src,method,want)
    for k in range(0,len(jobs),256):
        group=jobs[k:k+256]
        batch="".join(f"{p} {fuel} {m}\n" for p,m,_ in group)
        lines=subprocess.check_output([binary,"--batch"],text=True,input=batch,timeout=300).splitlines()
        assert len(lines)==len(group)
        for (p,mode,want),got in zip(group,lines):
            if got=="declined" and mode not in ["dispatch","harvest","auto"]:continue
            assert got==want,(mode,p,got,want,p.read_text()[:1000])
            accepted[mode]+=1
        print(k+len(group),"of",len(jobs),"checked",flush=True)
    print(len(jobs),"attempts,",sum(accepted.values()),"accepted exact answers",dict(accepted))
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--count",type=int,default=100)
    ap.add_argument("--fuel",type=int,default=5000000)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(dir=".") as d:run(args.binary,Path(d),args.count,args.fuel)
