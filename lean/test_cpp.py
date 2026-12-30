"""Run from lean/ with g++ and GMP installed."""
from pathlib import Path
from subprocess import check_output,check_call
from tempfile import TemporaryDirectory
binary = ".lake/build/bin/direct"
with TemporaryDirectory(dir=".") as scratch:
    check = Path(scratch)/"check"
    check_call(["g++","-std=c++17","-O1","../validation/check.cpp","-lgmpxx","-lgmp","-o",check])
    tests=0
    for cmd in ["--compile-trail","--compile"]:
        for p in sorted(Path("../tests/cnf-files").glob("*.cnf")):
            out=Path(scratch)/(p.stem+cmd+".bdnnf")
            report=check_output([binary,cmd,p,out],text=True).split()
            verify=check_output([check,out],text=True).split()
            assert report[1]==verify[0],(p,report,verify)
            read=check_output([binary,"--read-weighted",out,p,"count"],text=True).split()
            solve=check_output([binary,p],text=True).split()
            assert read==solve[3::2] and verify[0]==read[0],(p,read,verify,solve)
            tests+=1
        print(cmd,"cumulative C++ and Lean circuit comparisons",tests,flush=True)
    assert tests
