"""Whole-label join tests with a separate row-permutation oracle."""
from itertools import permutations, combinations
from pathlib import Path
from fractions import Fraction
import argparse,random,subprocess,tempfile
from stress_shared import multiply, price
from test_structural6 import cnf,plain

def latin(k,compact,r,units,weighted,permute=True):
    n=k**3
    vs=list(range(1,n+1))
    if permute: r.shuffle(vs)
    def x(i,j,s):return vs[(i*k+j)*k+s]
    rows=[]
    def forbid(g):
        rows.extend([[-a,-b] for a,b in combinations(g,2)])
    for i in range(k):
        for j in range(k):
            cell=[x(i,j,s) for s in range(k)]
            row=[x(i,s,j) for s in range(k)]
            col=[x(s,i,j) for s in range(k)]
            rows.extend([row,col])
            forbid(cell)
            if not compact:
                rows.append(cell)
                forbid(row)
                forbid(col)
    pins=[r.choice((-v,v)) for v in r.choices(vs,k=units)]
    rows.extend([[v] for v in pins])
    if permute:
        rows.extend(r.choices(rows,k=4))
        for c in rows:r.shuffle(c)
        r.shuffle(rows)
    if not units and not weighted:
        return cnf(n,rows),plain({2:2,3:12,4:576,5:161280}[k])
    def z():return (r.randrange(-2,4),r.randrange(-3,4))
    weights={a:z() for v in vs for a in (v,-v)}
    scale=z()
    meta=f"c MUST MULTIPLY BY {price(scale)} 0\n"
    meta+="".join(f"c p weight {v} {price(p)} 0\n" for v,p in weights.items())
    count=a=b=0
    def visit(used):
        nonlocal count,a,b
        i=len(used)
        if i==k:
            active={x(t,j,row[j]) for t,row in enumerate(used) for j in range(k)}
            if any((v>0)!=(abs(v) in active) for v in pins):return
            count+=1
            if weighted:
                term=scale
                for v in vs:term=multiply(term,weights[v if v in active else -v])
                a+=term[0]
                b+=term[1]
            return
        for perm in permutations(range(k)):
            if all(p[j]!=perm[j] for p in used for j in range(k)):visit(used+[perm])
    visit([])
    d=3**(n+1)
    if not weighted:return cnf(n,rows),plain(count)
    return cnf(n,rows,meta),f"models {count} projections {count} real {Fraction(a,d)} imag {Fraction(b,d)}"

def run(exe,count,seed,d):
    r=random.Random(seed)
    jobs=[]
    def add(src,want,budget=200000000):
        p=d/f"{len(jobs)}.cnf"
        p.write_text(src)
        jobs.append((p,budget,want))
        return p
    for k in range(2,6):
        for compact in [False,True]:
            src,want=latin(k,compact,r,0,False)
            p=add(src,want)
            if k==5:
                out=subprocess.check_output([exe,p,"200000000","labeltrace"],text=True,timeout=120).splitlines()
                assert out[0]==want and "placements 600 " in out[1],out
                print(out[1],flush=True)
    for j in range(count):
        add(*latin(2+j%3,bool(j%2),r,j%7,j%5!=0))
    src,want=latin(3,False,r,0,False,False)
    add(src,"declined",1)
    add("c p show 1 0\n"+src,"declined")
    add(cnf(4,[[1,2],[3,4],[-1,-2],[-3,-4]]),"declined")
    add(cnf(4,[[1,2],[3,4],[1,3],[2,4],[-1,-2],[-3,-4],[-1,-3]]),"declined")
    square=[[1,2],[3,4],[1,3],[2,4],[-1,-2],[-3,-4],[-1,-3],[-2,-4]]
    add(cnf(4,square),plain(2))
    add(cnf(4,square+[[]]),plain(0))
    add(cnf(4,[[]]+square),plain(0))
    batch="".join(f"{p} {k} labels\n" for p,k,_ in jobs)
    lines=subprocess.check_output([exe,"--batch"],text=True,input=batch,timeout=300).splitlines()
    assert len(lines)==len(jobs)
    for (p,_,want),got in zip(jobs,lines):
        assert got==want,(p,got,want,p.read_text())
    print(len(jobs),"whole-label checks passed")
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--count",type=int,default=80)
    ap.add_argument("--seed",type=int,default=91011)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory() as d:run(a.binary,a.count,a.seed,Path(d))
