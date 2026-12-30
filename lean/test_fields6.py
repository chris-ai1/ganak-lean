"""Evaluate the returned sparse polynomial at several rational points."""
from fractions import Fraction as Q
import itertools,random,subprocess,tempfile
from pathlib import Path
from stress_shared import models

def value(expr,x,y):
    total=0
    for term in expr.replace(" - "," + -").split(" + "):
        a,*factors=term.split("*")
        coef=Q(a)
        for f in factors:
            name,_,power=f.partition("^")
            coef*={"z0":x,"z1":y,"x0":x,"x1":y}[name]**int(power or 1)
        total+=coef
    return total

def run(root):
    p=Path(root)/"input.cnf"
    def query(data,mode="--laurent",n=2,valid=True):
        p.write_text(data)
        r=subprocess.run([".lake/build/bin/direct",mode,p,str(n)],text=True,capture_output=True,timeout=20)
        assert (r.returncode==0)==valid,(r,data)
        if valid:
            _,count,_,expr=r.stdout.strip().split(maxsplit=3)
            return int(count),expr
    ex="p cnf 2 1\n1 2 0\nc p weight 1 z0+1 0\nc p weight -1 z0^-1 0\nc p weight 2 z1+1 0\nc p weight -2 z1^-1 0\n"
    n,z=query(ex)
    assert n==3 and len(z.split(" + "))==8 and value(z,Q(2),Q(3))==15
    rng=random.Random(601)
    pts=[(Q(1),Q(-1)),(Q(2),Q(3)),(Q(3,5),Q(-5,7))]
    for k in range(72):
        n=rng.randrange(2,8)
        vs=list(range(1,n+1))
        rows=[[v*rng.choice([1,-1]) for v in rng.sample(vs,rng.randint(1,min(3,n)))] for _ in range(k%10)]
        shown=rng.sample(vs,k%(n+1))
        mask=sum(1<<(v-1) for v in shown)
        live=models(n,rows)
        images={m&mask for m in range(1<<n) if (live>>m)&1}
        src=f"p cnf {n} {len(rows)}\nc p show "+" ".join(map(str,shown))+" 0\n"
        src+="".join(" ".join(map(str,c))+" 0\n" for c in rows)
        x="z" if k%2 else "x"
        e=-2 if k%2 else 2
        poly=src+f"c MUST MULTIPLY BY -2/3*{x}1 0\n"
        modular=src
        for v in vs:
            poly+=f"c p weight {v} 1/2*{x}0^({e})*{x}1-{v} 0\n"
            modular+=f"c p weight {v} {-v} 0\n"
        got,expr=query(poly,"--laurent" if k%2 else "--poly")
        assert got==len(images)
        for a,b in pts:
            want=0
            for m in images:
                term=Q(-2,3)*b
                for v in shown:
                    w=Q(1,2)*a**e*b-v
                    term*=w if m&(1<<(v-1)) else 1-w
                want+=term
            assert value(expr,a,b)==want,(k,expr,want)
        mod=[2,7,21][k%3]
        count,res=query(modular,"--mod",mod)
        want=sum(__import__("math").prod(-v if m&(1<<(v-1)) else v+1 for v in shown) for m in images)
        assert count==len(images) and int(res)==want%mod
    for text in ["x2","x0^-2","1/0","x0+","1**x0",""]:
        query(f"p cnf 1 0\nc p weight 1 {text} 0\n","--poly",valid=False)
    query("p cnf 1 0\nc p weight 1 1/2 0\n","--mod",valid=False)
    print("72 polynomials at 3 rational points, 72 modular sums, 7 invalid inputs and Laurent example passed")
with tempfile.TemporaryDirectory(dir=".") as d: run(d)
