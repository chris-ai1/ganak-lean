"""Stress the large-file reader, including fallback and rejection paths."""
import subprocess,tempfile
from pathlib import Path
binary=".lake/build/bin/direct"
n=12000
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)/"runs.cnf"
    def check(m,rows,expected=None,meta=""):
        source=f"p cnf 3 {m}\n"+meta+rows
        assert len(source)>65536
        p.write_text(source)
        r=subprocess.run([binary,p,"200000000","plain"],text=True,capture_output=True,timeout=40)
        if expected is None:
            assert r.returncode==2 and "invalid DIMACS" in r.stdout,(r.returncode,r.stdout)
        else:
            assert r.returncode==0 and r.stdout.strip()==expected,(r.returncode,r.stdout,expected)
    rows="1 2 0\n"*n
    check(n,rows,"models 6 projections 6 real 6 imag 0")
    check(n,rows,"models 6 projections 2 real 1 imag 0","c p show 1 0\nc p weight 1 1/3 0\n")
    check(n+1,rows+"-1\n0\n","models 2 projections 2 real 2 imag 0")
    check(n+2,rows+"-1 0 -2 0\n","models 0 projections 0 real 0 imag 0")
    check(n+1,rows+"0\n","models 0 projections 0 real 0 imag 0")
    check(n+1,rows)
    check(n-1,rows)
    check(n,"4 2 0\n"*n)
    check(n,rows[:-2])
    print("9 large-file parser regressions passed")
