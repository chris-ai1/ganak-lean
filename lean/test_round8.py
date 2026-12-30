"""Independent oracles for the algebraic, cached dense and finite-domain routes."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import math, random, subprocess, tempfile
from stress_shared import generate, models
from test_structural6 import cnf, plain

binary = ".lake/build/bin/direct"
fuel = 200000000
def trace(path, mode, want):
    answer,detail = subprocess.check_output([binary,path,str(fuel),mode],text=True).splitlines()
    assert answer==want,(answer,want)
    print(mode,detail,flush=True)
    words=detail.split()
    return dict(zip(words[::2],map(int,words[1::2])))

def suite(root):
    jobs=[]
    rng=random.Random(801)
    def add(data,want,modes,limit=fuel):
        path=root/f"{len(jobs)}.cnf"
        path.write_text(data)
        for m in modes.split(): jobs.append((path,limit,m,want))
        return path
    for j in range(300):
        n,live,weighted,src=generate(80000+j)
        add(src,weighted,"add")
        raw="\n".join(s for s in src.splitlines() if not s.startswith("c"))+"\n"
        add(raw,plain(live.bit_count()),"joins add")
        if j<60: add(raw,plain(live.bit_count()),"prefix prefixadd prefixjoins prefixshared")
        if j<16:
            add(raw,"declined","joins add domain",0)
            add(src,"declined","joins domain")
    for n in range(8):
        for rows in [[],[[]]]+([[[1],[-1]],[[1,1],[-1,1]]] if n else []):
            add(cnf(n,rows),plain(models(n,rows).bit_count()),"joins add domain")
    for j in range(200):
        n=rng.randrange(2,12)
        rows=[[v*rng.choice([-1,1]) for v in rng.sample(range(1,n+1),2)]
              for _ in range(rng.randint(1,3*n))]
        add(cnf(n,rows),plain(models(n,rows).bit_count()),"domain joins add")
    def csp(widths,edges,bans,extra=0):
        cells=[]
        rows=[]
        n=0
        for k in widths:
            row=[rng.choice([-1,1])*x for x in range(n+1,n+k+1)]
            n+=k
            cells.append(row)
            rows.append(row)
            rows.extend([[-x,-y] for x,y in combinations(row,2)])
        for a,b,x,y in edges: rows.append([-cells[a][x],-cells[b][y]])
        for a,x in bans: rows.append([-cells[a][x]])
        z=sum(all(t[a]!=x or t[b]!=y for a,b,x,y in edges)
              and all(t[a]!=x for a,x in bans) for t in product(*map(range,widths)))
        return cnf(n+extra,rows),plain(z<<extra)
    for j in range(180):
        widths=[rng.randrange(3,6) for _ in range(rng.randrange(2,7))]
        edges=[(a,b,x,y) for a,b in combinations(range(len(widths)),2)
               for x in range(widths[a]) for y in range(widths[b]) if rng.random()<0.17]
        bans=[(a,rng.randrange(k)) for a,k in enumerate(widths) if rng.random()<0.33]
        src,want=csp(widths,edges,bans,j%3)
        add(src,want,"domain")
    for k in [3,4,5]:
        edges=[(a,b,j,j) for a,b in combinations(range(5),2) for j in range(k)]
        for es,bans in [(edges,[]),(edges,[(2,0)]),(edges[:-1],[])]:
            src,want=csp([k]*5,es,bans)
            p=add(src,want,"domain")
            if k==5 and es==edges and not bans:
                s=trace(p,"domaintrace",plain(math.factorial(k)))
                assert s["permutations"]==120 and s["pruned"]>0
    blocks=[[x,x+1] for x in range(1,101,2)]
    p=add(cnf(100,blocks),plain(3**50),"domain joins add")
    for mode in ["domaintrace","jointrace"]:
        t=trace(p,mode,plain(3**50))
        assert t["joinHits"]>=48 and t["reused"]>0
    row=list(range(1,121))
    p=add(cnf(120,[row,row]),plain(2**120-1),"add")
    s=trace(p,"addtrace",plain(2**120-1))
    assert s["reused"]>=120 and s["applyHits"]>0
    add(cnf(120,[row]),"declined","joins")
    add(cnf(120,[row],"c p show 1 2 0\n"),f"models {2**120-1} projections 4 real 4 imag 0","add")
    # A weighted cancellation must not erase a feasible projection.
    add(cnf(2,[],"c p show 1 0\nc p weight 1 -1 0\nc p weight -1 1 0\n"),
        "models 4 projections 2 real 0 imag 0","add")
    for start in range(0,len(jobs),150):
        group=jobs[start:start+150]
        lines=subprocess.check_output([binary,"--batch"],text=True,timeout=120,
             input="".join(f"{p} {k} {m}\n" for p,k,m,_ in group)).splitlines()
        assert len(lines)==len(group)
        for (p,k,m,w),got in zip(group,lines):
            assert got==w,(p.read_text()[:1000],k,m,w,got)
    print(len(jobs),"checks passed",Counter(j[2] for j in jobs))

if __name__=="__main__":
    with tempfile.TemporaryDirectory(dir=".") as d: suite(Path(d))
