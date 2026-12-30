"""Measure strict route acceptance separately from the fallback-enabled CLI."""
from collections import Counter
import subprocess
from pathlib import Path
import re
from fractions import Fraction
paths=sorted(Path("../tests/cnf-files").glob("*.cnf"))
def batch(mode,fuel):
    inp="".join(f"{p} {fuel} {mode}\n" for p in paths)
    return subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input=inp,timeout=180).splitlines()
gold=batch("plain",200000000)
assert len(gold)==len(paths)==34
for p,line in zip(paths,gold):
    expected=set(map(Fraction,re.findall(r"exact arb (?:int|frac) ([-0-9/]+)\$",p.read_text())))
    assert len(expected)==1 and line.endswith(f" real {expected.pop()} imag 0"),(p,line)
strict="affine hamming control placement relations comparison condition tables coverage circuit finite bdd sweep threshold residual project".split()
solved=set()
for mode in strict:
    lines=batch(mode,3000000)
    assert len(lines)==len(paths)
    accepted=[]
    for p,want,got in zip(paths,gold,lines):
        if got=="declined": continue
        assert got==want,(mode,p,want,got)
        solved.add(p)
        accepted.append(p.stem)
    print(mode,len(accepted),"/",len(paths),*accepted,flush=True)
print("Combined strict routes",len(solved),"/",len(paths))
out=batch("autotrace",200000000)
assert out[::2]==gold,(out,gold)
print("Automatic route selection",dict(Counter(out[1::2])))
