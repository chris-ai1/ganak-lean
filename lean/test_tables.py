"""Dense bucket counts compared with the independent bitset oracle."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from stress_shared import generate

def fib(n):
    a,b=0,1
    for _ in range(n):
        a,b=b,a+b
    return a

with TemporaryDirectory(dir=".") as scratch:
    jobs=[]
    expected=[]
    def add(src,want,mode="tables",budget=200000000):
        p=Path(scratch)/f"{len(jobs)}.cnf"
        p.write_text(src)
        jobs.append(f"{p} {budget} {mode}\n")
        expected.append(want)
    for k in range(5000,6500):
        n,_,want,src=generate(k)
        if n<=9:
            add(src,want)
        if k<5100:
            add(src,want,"eliminate")
    for n in [2,3,10,100,1000,5000]:
        path=f"p cnf {n} {n-1}\n"+"".join(f"{i} {i+1} 0\n" for i in range(1,n))
        z=fib(n+2)
        add(path,f"models {z} projections {z} real {z} imag 0")
        add(path+"c p show 0\n",f"models {z} projections 1 real 1 imag 0")
    wide="p cnf 10 1\n1 2 3 4 5 6 7 8 9 10 0\n"
    add(wide,"declined")
    add(wide,"models 1023 projections 1023 real 1023 imag 0","eliminate")
    add("p cnf 2 1\n1 2 0\n","declined",budget=2)
    add("p cnf 3 2\n1 2 0\n-1 2 0\n","models 4 projections 4 real 4 imag 0")
    add("p cnf 0 0\n","models 1 projections 1 real 1 imag 0")
    out=subprocess.check_output([".lake/build/bin/direct","--batch"],text=True,input="".join(jobs)).splitlines()
    assert len(out)==len(jobs),len(out)
    for j,(a,b) in enumerate(zip(out,expected)):
        assert a==b,(j,a,b,Path(jobs[j].split()[0]).read_text()[:1000])
    print(len(out),"table and fallback cases passed")
