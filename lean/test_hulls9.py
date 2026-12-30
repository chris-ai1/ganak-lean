"""Selector hull and moment tests over labelled, shuffled CNFs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools,random,subprocess,argparse
from test_coverage9 import priced,selectors
from test_structural6 import plain,cnf
from stress_shared import models

def paired(rng,m,blocks,width):
    coords=width*blocks*2
    rows=[[x,x+1] for x in range(1,coords+1,2)]
    for b in range(blocks):
        for point in range(1<<width):
            if rng.randrange(4): continue
            rows.append([-(1+2*(b*width+j)+((point>>j)&1)) for j in range(width)])
    for i in range(m):
        bridge=[]
        for b in range(blocks):
            z=coords+i*blocks+b+1
            bridge.append(z)
            for j in range(width):
                rows.append([-z,1+2*(b*width+j)+rng.randrange(2)])
        rows.append(bridge)
    n=coords+m*blocks
    perm=[0]+rng.sample(range(1,n+1),n)
    rng.shuffle(rows)
    return n,[[perm[x] if x>0 else -perm[-x] for x in r] for r in rows]

def run(root,exe,ncases,start):
    jobs=[]
    def add(src,want,modes,k=200000000):
        p=root/str(len(jobs))
        p.write_text(src)
        for mode in modes.split(): jobs.append((p,k,mode,want))
        return p
    def trace(p,mode,want):
        a,b=subprocess.check_output([exe,p,"200000000",mode],text=True,timeout=60).splitlines()
        assert a==want,(a,want)
        print(mode,b,flush=True)
        words=b.split()
        return dict(zip(words[::2],map(int,words[1::2])))
    n,rs=selectors(64)
    p=add(cnf(n,rs),plain(2),"moments selectors")
    t=trace(p,"momenttrace",plain(2))
    assert t["classes"]==2 and t["terms"]==33**2,t
    t=trace("../tests/cnf-files/grouped_selector_count.cnf","hulltrace",plain(12))
    assert t["pairs"]==4 and t["bridges"]==2
    # A row picks a nonempty subset of three identical-target selectors.
    # Both sides of the first pair must be present. The rest are unconstrained pairs.
    rows=[[i,i+1] for i in range(1,65,2)]+[[65,66,67]]
    for x in range(65,68): rows.extend([[-x,1],[-x,2]])
    add(cnf(68,rows),plain(7*3**31*2),"hulls selectors moments")
    for j in range(start,start+ncases):
        rng=random.Random(8220+j)
        n,rs=paired(rng,1+j%3,2,2)
        want=plain(models(n,rs).bit_count())
        add(cnf(n,rs),want,"hulls")
        if j%3==0:
            src,weighted=priced(n,rs,list(range(1,n+1)),rng)
            add(src,weighted,"hulls")
            add(src,"declined","moments")
        # A guard spanning multiple otherwise independent variables
        # can use the general selector method even if moments declines.
        n,rs=selectors(2+j%3,j%2==1)
        if j%3==0: rs.append([-1,-2])
        want=plain(models(n,rs).bit_count())
        add(cnf(n,rs),want,"selectors moments")
    for k in range(0,len(jobs),150):
        group=jobs[k:k+150]
        stream="".join(f"{p} {f} {m}\n" for p,f,m,_ in group)
        lines=subprocess.check_output([exe,"--batch"],text=True,input=stream,timeout=180).splitlines()
        assert len(lines)==len(group),(k,len(lines))
        for (p,f,m,w),got in zip(group,lines): assert got==w,(k,m,p.read_text(),w,got)
    print("Hull and moment checks passed",len(jobs))

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--count",type=int,default=128)
    ap.add_argument("--start",type=int,default=0)
    a=ap.parse_args()
    with TemporaryDirectory(dir=".") as d: run(Path(d),a.binary,a.count,a.start)
