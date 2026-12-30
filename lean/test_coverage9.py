"""Brute-force tests for conditional requests and optional suppliers.
The two wide selector cases follow Ganak tests/coverage_counts.cpp.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, random, subprocess, argparse
from stress_shared import expected,models,price
from test_structural6 import cnf,plain

def priced(n,rows,shown,rng):
    def z(): return (rng.randint(-3,4),rng.randint(-3,4))
    weights={x:z() for v in range(1,n+1) for x in (v,-v)}
    scale=z()
    meta="c p show "+" ".join(map(str,shown))+" 0\n"
    meta+=f"c MUST MULTIPLY BY {price(scale)} 0\n"
    meta+="".join(f"c p weight {x} {price(p)} 0\n" for x,p in weights.items())
    return cnf(n,rows,meta),expected(models(n,rows),shown,weights,scale)

def selectors(m,single=False):
    rs=[[1,2],[-1,-2],[3,4],[-3,-4]]
    for j in range(m):
        a,b=5+2*j,6+2*j
        rs.append([a,b])
        for v,base in [(a,1),(b,3)]:
            rs.append([-v,base+j%2])
            if not single or j: rs.append([-v,-(base+1-j%2)])
    return 4+2*m,rs

def run(root,exe,ncases,start):
    jobs=[]
    def add(src,want,modes,k=200000000):
        p=root/str(len(jobs))
        p.write_text(src)
        for mode in modes.split(): jobs.append((p,k,mode,want))
        return p
    def trace(p,mode,want):
        lines=subprocess.check_output([exe,p,"200000000",mode],text=True,timeout=60).splitlines()
        assert len(lines)==2 and lines[0]==want,(mode,lines,want)
        print(mode,lines[1],flush=True)
        words=lines[1].split()
        return dict(zip(words[::2],map(int,words[1::2])))
    n,rs=selectors(64)
    p=add(cnf(n,rs),plain(2),"selectors")
    assert trace(p,"selectortrace",plain(2))["bridges"]==64
    rs=[[1,2]]+[[-1-v%2,v] for v in range(3,55)]
    add(cnf(54,rs),plain(2**27+1),"selectors")
    rs=[[x,j+1,j+2] for j in range(1,301,3) for x in (j,-j)]
    p=add(cnf(300,rs),plain(6**100),"requests")
    t=trace(p,"requesttrace",plain(6**100))
    assert t["supports"]==100 and t["lanes"]==1 and t["guards"]==200,t
    # Hidden x offers either row, never both. The projected pair (false,false) is impossible.
    rs=[[1,2],[-1,3]]
    want="models 4 projections 3 real 3 imag 0"
    p=add(cnf(3,rs,"c p show 2 3 0\n"),want,"requests")
    assert trace(p,"requesttrace",want)["alternatives"]==2
    for j in range(start,start+ncases):
        rng=random.Random(j*13+9813)
        n=rng.randrange(4,11)
        rs=[]
        for _ in range(rng.randint(1,8)):
            a,b,c,d=rng.sample(range(1,n+1),4)
            x,y=[t*rng.choice([-1,1]) for t in (a,b)]
            rs.extend([[x,y,c],[x,y,-d]])
        rng.shuffle(rs)
        shown=[v for v in range(1,n+1) if rng.getrandbits(1)]
        src,want=priced(n,rs,shown,rng)
        add(src,want,"requests harvest")
        n,rs=selectors(2+j%3,j%2==1)
        # Permute both signs and labels without assuming a fixed DIMACS layout.
        perm=rng.sample(range(1,n+1),n)
        relabel=[0]+[v*rng.choice([-1,1]) for v in perm]
        rs=[[relabel[abs(x)]*(1 if x>0 else -1) for x in r] for r in rs]
        rng.shuffle(rs)
        shown=perm[:4]+[v for v in perm[4:] if rng.getrandbits(1)]
        src,want=priced(n,rs,shown,rng)
        add(src,want,"selectors harvest")
        if j==start: add(src,"declined","selectors requests harvest",0)
    for k in range(0,len(jobs),96):
        group=jobs[k:k+96]
        stream="".join(f"{p} {f} {m}\n" for p,f,m,_ in group)
        lines=subprocess.check_output([exe,"--batch"],text=True,input=stream,timeout=180).splitlines()
        assert len(lines)==len(group),(k,len(lines))
        for (p,f,m,w),got in zip(group,lines):
            assert got==w,(k,p,m,p.read_text(),w,got)
        if k%960==0: print("checked",k+len(group),flush=True)
    print("Coverage and restart checks passed",len(jobs),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--binary",default=".lake/build/bin/direct")
    parser.add_argument("--count",type=int,default=128)
    parser.add_argument("--start",type=int,default=0)
    a=parser.parse_args()
    with TemporaryDirectory(dir=".") as d: run(Path(d),a.binary,a.count,a.start)
