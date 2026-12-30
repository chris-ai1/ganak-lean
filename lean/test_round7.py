"""Cross-check the native binary using Boolean and finite-domain enumeration."""
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import random, subprocess
from stress_shared import generate, models
from test_structural6 import cnf, plain

def main(root):
    jobs = []
    rng = random.Random(7301)
    def add(data, want, modes, budget=200000000):
        p = root / f"{len(jobs)}.cnf"
        p.write_text(data)
        for mode in modes.split():
            jobs.append((p,budget,mode,want))
        return p
    dyn = "restartcubes componentcubes conflictcubes"
    for j in range(500):
        n,live,weighted,src = generate(j+77000)
        add(src, weighted, dyn)
        rows = [s for s in src.splitlines() if not s.startswith("c")]
        raw = "\n".join(rows)+"\n"
        add(raw, plain(live.bit_count()), "prefix restartcubes")
        if j < 20:
            add(src,"declined","prefix colors symmetry")
            add(raw,"declined",dyn+" prefix symmetry colors",0)
    def palette(n,k,edges,bans,twist=False):
        cells = [[(i*k+j+1)*rng.choice([-1,1]) for j in range(k)] for i in range(n)]
        rows = []
        for vs in cells:
            row = vs.copy()
            rng.shuffle(row)
            rows.append(row)
            rows.extend([[-x,-y] for x,y in combinations(row,2)])
        for a,b in edges:
            for j in range(k):
                t = (j+1)%k if twist and (a,b)==(0,1) else j
                rows.append([-cells[a][j],-cells[b][t]])
        rows.extend([[-cells[i][j]] for i,j in bans])
        return cnf(n*k+1,rows)
    for _ in range(150):
        n,k = rng.randint(3,6),rng.randint(3,5)
        edges = [e for e in combinations(range(n),2) if rng.random()<0.5]
        bans = [(i,rng.randrange(k)) for i in range(n) if rng.random()<0.4]
        z = sum(all(v[a]!=v[b] for a,b in edges) and all(v[a]!=j for a,j in bans)
                for v in product(range(k),repeat=n))
        add(palette(n,k,edges,bans),plain(2*z),"colors finite")
    bad = palette(3,3,[(0,1),(1,2),(0,2)],[],True)
    add(bad,"declined","colors")
    rows = [list(map(int,x.split()[:-1])) for x in bad.splitlines()[1:]]
    add(bad,plain(models(10,rows).bit_count()),"finite")
    star = palette(8,64,[(0,j) for j in range(1,8)],[])
    p = add(star,plain(2*64*63**7),"colors finite")
    binary = ".lake/build/bin/direct"
    t = subprocess.check_output([binary,p,"200000000","colortrace"],text=True)
    assert int(t.split()[-1]) >= 63,t
    print(t.strip(),flush=True)
    for j in range(80):
        row = [i*rng.choice([-1,1]) for i in rng.sample(range(1,10),4)]
        rows = [row,[-x for x in row]]
        add(cnf(9,rows),plain(models(9,rows).bit_count()),"symmetry prefix")
    batch = "".join(f"{p} {k} {m}\n" for p,k,m,_ in jobs)
    lines = subprocess.check_output([binary,"--batch"],input=batch,text=True,timeout=240).splitlines()
    assert len(lines)==len(jobs),(len(lines),len(jobs))
    for (p,k,m,w),got in zip(jobs,lines):
        assert got==w,(p.read_text()[:1000],k,m,w,got)
    print("Round 7 checks",len(lines),dict(Counter(t[2] for t in jobs)))

if __name__=="__main__":
    with TemporaryDirectory() as d:
        main(Path(d))
