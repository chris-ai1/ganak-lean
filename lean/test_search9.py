"""Public command contracts and exact results for search, reuse and restarts."""
from pathlib import Path
import tempfile,subprocess
from test_structural6 import cnf,plain
from stress_shared import models

binary=".lake/build/bin/direct"
fuel="200000000"
def call(args,want):
    cp=subprocess.run([binary,*args],text=True,capture_output=True,timeout=120)
    assert cp.returncode==0,(args,cp)
    got,trace=cp.stdout.splitlines()
    assert got==want,(got,want,args)
    words=trace.split()
    assert len(words)%2==0
    return dict(zip(words[::2],map(int,words[1::2])))

with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"query.cnf"
    q=Path("../tests/cnf-files/arjun_keep_projection.cnf")
    st=call(["--components",q,fuel,"tables","bdd"],"models 14 projections 6 real 3/25 imag 0")
    assert st["via_tables"]==st["accepted"]==st["afterDecision"]==2,st
    print("Component dispatch",st["accepted"],"accepted after decisions")
    st=call(["--components",q,fuel,"words"],"models 14 projections 6 real 3/25 imag 0")
    assert st["attempts"]>0 and st["accepted"]==0,st
    rows=[[1,2],[-2,3],[-3,4],[-4,5],[-5,6],[-6,7],[-7,8]]
    p.write_text(cnf(8,rows))
    want=plain(models(8,rows).bit_count())
    for trigger in ["decisions","conflicts","components"]:
        for cap in (0,1,16):
            st=call(["--harvest",p,fuel,trigger,"1",str(cap)],want)
            if cap==0:assert st["generators"]==0 and st["ledgerUsed"]==0,st
            assert st["cubeRestarts"]<=cap and st["completed"]+st["cut"]==st["cubeSplits"]+1+st["fragments"],st
    for args in [["--components",p,fuel,"unknown"],["--harvest",p,fuel,"bad","1","16"],
                 ["--harvest",p,fuel,"decisions","x","16"]]:
        assert subprocess.run([binary,*args],capture_output=True,timeout=30).returncode==2,args
    rows=[[1,2],[1,-2],[-1,3]]
    p.write_text(cnf(3,rows))
    st=call([p,fuel,"commontrace"],plain(2))
    assert st["forced"]==2 and st["samples"]>=2,st
    print("Forced literals",st["forced"])
    rows=[[1,2,3],[-1,-4,-5],[-1,6],[-1,7]]
    p.write_text(cnf(8,rows))
    st=call([p,fuel,"cofactortrace"],plain(models(8,rows).bit_count()))
    print("Cofactors",st)
    st=call(["--cofactors",p,fuel,"1"],plain(120))
    assert st["hits"]==1 and st["prefixes"]==2,st
    assert subprocess.run([binary,"--cofactors",p,fuel,"invalid"],capture_output=True,timeout=30).returncode==2
    # The cyclic triple system has 294294531 valid binary strings.
    # This allowance covers baseline search but no generator discovery.
    p.write_text(cnf(32,[[1+i,1+(i+1)%32,1+(i+2)%32] for i in range(32)]))
    for command in ["--restart-cubes","--harvest"]:
        st=call([command,p,"41000","decisions","1","0"],plain(294294531))
        assert st["cubeRestarts"]==0 and st["ledgerUsed"]==0,st
    print("20 command checks passed")
