"""Compare the same counting configuration with and without binary minimization."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from stress_shared import generate

D=".lake/build/bin/direct"
fixture=Path("../tests/cnf-files/bjdefer.cnf")
with TemporaryDirectory(dir=".") as scratch:
    jobs=[]
    wants=[]
    for k in range(129000,129128):
        _,_,answer,src=generate(k)
        path=Path(scratch)/f"{k}.cnf"
        path.write_text(src)
        wants.append(answer)
        for setting in (0,1):
            jobs.append(f"{path} pre=0 advanced=0 rank=none defer=1 binary={setting} stats=1\n")
    lines=subprocess.check_output([D,"--solve-batch"],text=True,input="".join(jobs)).splitlines()
    assert len(lines)==len(jobs)*2
    for j,want in enumerate(wants):
        off,a,on,b=lines[4*j:4*j+4]
        assert off==on==want,(j,off,on,want)
        assert "binaryTried 0 binaryRemoved 0" in a
    print(len(jobs),"configured answers correct")
    for defer in (0,1):
        for binary in (0,1):
            opts=["pre=0","advanced=0","rank=none",f"defer={defer}",f"binary={binary}","stats=1"]
            output=subprocess.check_output([D,"--solve",fixture,*opts],text=True).splitlines()
            assert output[0]=="models 2472 projections 2472 real 2472 imag 0"
            pairs=output[1].split()
            info=dict(zip(pairs[::2],map(int,pairs[1::2])))
            assert (info["binaryRemoved"]>0)==bool(binary)
            print(f"defer={defer} binary={binary}",info["decisions"],"decisions,",info["binaryRemoved"],"removed")
