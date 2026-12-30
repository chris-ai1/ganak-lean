"""Optional check using a separately built Round 8 direct executable."""
import argparse,subprocess
from pathlib import Path
from test_examples9 import cases

prior="affine hamming control placement relations symmetry comparison tables coverage circuit finite bdd sweep threshold condition residual project joins domain add".split()
extra="determined labels words anchor transfer distance hulls moments selectors requests separator quadratic cofactors common".split()

def batch(exe,jobs):
    cmd="".join(f"{p} {k} {m}\n" for p,k,m in jobs)
    lines=subprocess.check_output([exe,"--batch"],text=True,input=cmd,timeout=240).splitlines()
    assert len(lines)==len(jobs),(exe,len(lines),len(jobs))
    return lines

def check(o,paths,expected):
    def measure(exe,modes):
        counts=set()
        jobs=[(p,o.fuel,m) for p in paths for m in modes]
        for (p,_,m),a in zip(jobs,batch(exe,jobs)):
            if a=="declined":continue
            assert a==expected[p],(p,m,a,expected[p])
            counts.add((p,m))
        return counts
    old=measure(o.previous,prior)
    new=measure(o.binary,prior+extra)
    a={p for p,_ in old}
    b={p for p,_ in new}
    label=lambda ps:sorted(p.stem for p in ps)
    print(len(paths),"inputs at",o.fuel,"per mode")
    print("Round 8",len(a),"distinct,",len(old),"accepted mode/input pairs")
    print("Round 9",len(b),"distinct,",len(new),"accepted mode/input pairs")
    print("Newly covered",label(b-a),"lost",label(a-b),"neither",label(set(paths)-a-b))
    print("Shared modes",len(old.symmetric_difference({x for x in new if x[1] in prior})),"acceptance changes",flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("previous",help="path to the earlier direct executable")
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--fuel",type=int,default=200000)
    o=ap.parse_args()
    ps=sorted(Path("../tests/cnf-files").glob("*.cnf"))
    assert len(ps)==34
    wants=batch(o.binary,[(p,200000000,"plain") for p in ps])
    assert "declined" not in wants
    check(o,ps,dict(zip(ps,wants)))
    examples={Path("../examples")/f:w for f,_,w in cases if not f.startswith("../")}
    check(o,sorted(examples),examples)
