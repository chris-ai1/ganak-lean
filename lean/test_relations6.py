from stress_shared import models
from itertools import combinations
from pathlib import Path
import tempfile,subprocess,random
r=random.Random(6060)
with tempfile.TemporaryDirectory(dir=".") as scratch:
    jobs=[]
    wants=[]
    def add(n,rows,mode,want=None,meta=""):
        path=Path(scratch)/f"{len(wants)}.cnf"
        path.write_text(f"p cnf {n} {len(rows)}\n"+meta+"".join(" ".join(map(str,c))+" 0\n" for c in rows))
        jobs.append(f"{path} 200000000 {mode}\n")
        if want is None:
            z=models(n,rows).bit_count()
            want=f"models {z} projections {z} real {z} imag 0"
        wants.append(want)
    for k in range(512):
        n=r.randint(4,11)
        vs=list(range(1,n+1))
        rows=[]
        for _ in range(r.randint(1,8)):
            c=[v*r.choice([-1,1]) for v in r.sample(vs,4)]
            rows.extend([c,[-v for v in c[::-1]]])
        if k%2: rows.append([1,-3])
        if k%3==0: rows.append([-2])
        r.shuffle(rows)
        add(n,rows,"comparison")
        R=r.randint(2,4)
        width=3
        cells=[v*r.choice([-1,1]) for v in range(1,R*width+1)]
        r.shuffle(cells)
        scopes=[cells[j:j+width] for j in range(0,len(cells),width)]
        rows=list(scopes)
        for a,b in combinations(scopes,2):
            for x,y in zip(a,b):
                if r.getrandbits(1): rows.append([-x,-y])
        if len(rows)==len(scopes): rows.append([-cells[0],-cells[3]])
        rows.append(rows[-1][::-1])
        for c in rows:r.shuffle(c)
        r.shuffle(rows)
        add(R*width+1,rows,"relations")
    for k in range(128):
        n=r.randint(4,8)
        b=r.randint(2,n)
        shown=list(range(1,n+1))
        rows=[[x,n+x] for x in shown]+[[-x,-n-x] for x in shown]
        rows+=[list(q) for q in combinations([n+x for x in shown],b)]
        rows+=[[1,-2]]
        meta="c p show "+" ".join(map(str,shown))+" 0\n"
        for mode in ["hamming","threshold"]:add(2*n,rows,mode,meta=meta)
    add(4,[[1,2,3,4]],"comparison","declined")
    add(6,[[1,2,3],[4,5,6],[-1,-5],[-2,-5]],"relations","declined")
    add(6,[[1,2,3],[4,5,6],[-1,5]],"relations","declined")
    add(4,[[1,2],[1,3],[1,4]],"hamming","declined","c p show 1 2 3 4 0\n")
    lines=subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input="".join(jobs),timeout=120).splitlines()
    assert len(lines)==len(wants),len(lines)
    for j,(a,b) in enumerate(zip(lines,wants)):
        assert a==b,(j,a,b,jobs[j],Path(jobs[j].split()[0]).read_text()[:1000])
    print(len(lines),"signed comparison, set-label and projection checks passed")
