"""Measure accepted answers under a common small work budget, no fallback."""
from pathlib import Path
import subprocess
paths=sorted(Path("../tests/cnf-files").glob("*.cnf"))
def batch(mode,fuel):
    inp="".join(f"{p} {fuel} {mode}\n" for p in paths)
    return subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input=inp,timeout=120).splitlines()
gold=batch("plain",200000000)
assert len(gold)==len(paths)==34 and "declined" not in gold
for mode in ["joins","domain","add","prefixjoins","prefixadd","prefixshared"]:
    answers=batch(mode,50000)
    assert len(answers)==len(paths)
    accepted=[]
    for p,want,got in zip(paths,gold,answers):
        if got=="declined": continue
        assert got==want,(mode,p,want,got)
        accepted.append(p.stem)
    print(mode,len(accepted),"/",len(paths),*accepted,flush=True)
