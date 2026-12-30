"""Cross-check strict structural routes and drop-out behavior independently."""
from stress_shared import expected,models,price
from pathlib import Path
from tempfile import TemporaryDirectory
import random,subprocess
from collections import Counter

def plain(n):
    return f"models {n} projections {n} real {n} imag 0"

def cnf(n,rows,meta=""):
    return f"p cnf {n} {len(rows)}\n"+meta+"".join(" ".join(map(str,c))+" 0\n" for c in rows)

def main(root):
    jobs=[]
    wants=[]
    def add(data,want,modes,budget=200000000):
        p=root/f"{len(jobs)}.cnf"
        p.write_text(data)
        for mode in modes.split():
            jobs.append(f"{p} {budget} {mode}\n")
            wants.append(want)
    r=random.Random(606)
    sign=lambda x:x*r.choice([1,-1])
    for seed in range(384):
        # Visible connectors have private hidden partners. Even if several
        # witnesses satisfy one fragment, its price enters just once.
        k=r.randint(3,6)
        vs=list(range(1,k+1))
        rows=[[sign(v),sign(v+k)] for v in vs]
        rows+=[[sign(v) for v in vs] for _ in range(r.randint(1,6))]
        shown=vs+[v+k for v in vs if r.randrange(2)]
        prices={x:(r.randint(-3,4),r.randint(-2,3)) for v in range(1,2*k+1) for x in (v,-v)}
        scale=(r.randrange(-3,3),r.randrange(-2,3))
        meta="c p show "+" ".join(map(str,shown))+" 0\n"
        meta+=f"c MUST MULTIPLY BY {price(scale)} 0\n"
        meta+="".join(f"c p weight {x} {price(p)} 0\n" for x,p in prices.items())
        want=expected(models(2*k,rows),shown,prices,scale)
        add(cnf(2*k,rows,meta),want,"coverage bdd bddfront cubes auto")
    for seed in range(512):
        n=r.randint(5,11)
        vs=list(range(1,n))
        # Last variable is pinned or linked, ensuring one known equation.
        rows=[[n]] if seed%2 else [[n,1],[-n,-1]]
        for _ in range(r.randint(1,9)):
            x,y,g=map(sign,r.sample(vs,3))
            rows.extend([[x,y,g],[-x,-y,g]])
        rows += [[sign(x) for x in r.sample(vs,3)] for _ in range(r.randrange(4))]
        z=models(n,rows).bit_count()
        add(cnf(n,rows),plain(z),"control finite bdd auto")
        if seed%2==0:
            # Hiding a dependent coordinate leaves the image injective.
            meta="c p show "+" ".join(map(str,vs))+" 0\n"
            add(cnf(n,rows,meta),plain(z),"control bdd cubes")
    for n in [2,17,257,4096]:
        a,b=1,2
        for _ in range(1,n): a,b=b,a+b
        add(cnf(n,[[j,j+1] for j in range(1,n)]),plain(b),"bdd bddfront")
    add(cnf(3,[[1,2,3]],"c p show 1 2 0\n"),"declined","coverage finite")
    add(cnf(2,[[1,2]]),"declined","coverage bdd bddfront control cubes finite circuit residual",1)
    add(cnf(0,[]),plain(1),"bdd cubes auto")
    add(cnf(1,[[]]),plain(0),"bdd cubes auto")
    add(cnf(3,[[1,-1],[2,2,2]]),plain(4),"bdd cubes auto")
    out=subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input="".join(jobs),timeout=240).splitlines()
    assert len(out)==len(jobs),(len(out),len(jobs))
    for j,(a,b) in enumerate(zip(out,wants)):
        assert a==b,(j,jobs[j],a,b,Path(jobs[j].split()[0]).read_text()[:1000])
    print(len(out),"checks passed",Counter(j.split()[2] for j in jobs))

if __name__=="__main__":
    with TemporaryDirectory(dir=".") as d: main(Path(d))
