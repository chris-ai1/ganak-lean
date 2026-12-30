"""Measure strict recognition separately from fallback on the reference set."""
from pathlib import Path
import argparse,subprocess
from collections import Counter

modes="words anchor transfer distance hulls moments selectors requests separator quadratic labels determined cofactors common".split()
def main(o):
    paths=sorted(Path("../tests/cnf-files").glob("*.cnf"))
    assert len(paths)==34
    def batch(mode,fuel):
        stream="".join(f"{p} {fuel} {mode}\n" for p in paths)
        proc=subprocess.run([o.binary,"--batch"],text=True,capture_output=True,input=stream,timeout=300)
        lines=proc.stdout.splitlines()
        assert proc.returncode==0 and len(lines)==len(paths) and not proc.stderr,(mode,proc.stderr)
        return lines
    gold=batch("plain",200000000)
    assert "declined" not in gold
    accepted=Counter()
    for mode in modes:
        hits=[]
        for p,want,got in zip(paths,gold,batch(mode,o.fuel)):
            if got=="declined":continue
            assert got==want,(mode,p,got,want)
            hits.append(p.stem)
            accepted[p.stem]+=1
        print(mode,len(hits),"/",len(paths),*hits,flush=True)
    print("Matched",sum(accepted.values()),"strict answers on",len(accepted),"distinct fixtures at",o.fuel,"per method")
    for mode in ["dispatch","harvest","auto"]:
        got=batch(mode,200000000)
        for p,w,a in zip(paths,gold,got):assert w==a,(mode,p,w,a)
        print(mode,len(got),"full summaries match plain",flush=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--fuel",type=int,default=200000)
    main(ap.parse_args())
