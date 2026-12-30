"""Optional dense capacity test. The 64 by 64 encoding has 129024 exclusions."""
from pathlib import Path
from itertools import combinations
import argparse,subprocess,tempfile
from test_structural6 import cnf,plain

def board(n):
    rows=[[1+n*i+j for j in range(n)] for i in range(n)]
    # Exactly one in every row follows from the per-column capacities.
    # Repeating the first row forces certification on distinct scopes.
    clauses=rows+[rows[0][::-1]]
    for col in zip(*rows):
        clauses.extend([-a,-b] for a,b in combinations(col,2))
    clauses.extend([[rows[i][i]] for i in range(n-2)])
    return cnf(n*n,clauses)

def check(root,n,binary):
    p=root/f"board{n}.cnf"
    p.write_text(board(n))
    proc=subprocess.run([binary,p,"400000000","labeltrace"],capture_output=True,text=True,timeout=900)
    lines=proc.stdout.splitlines()
    assert proc.returncode==0 and len(lines)==2 and lines[0]==plain(2),(n,proc.returncode,lines,proc.stderr)
    print(n,*lines,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",default=".lake/build/bin/direct")
    ap.add_argument("--size",type=int,default=64,choices=range(3,65))
    o=ap.parse_args()
    with tempfile.TemporaryDirectory() as d:check(Path(d),o.size,o.binary)
