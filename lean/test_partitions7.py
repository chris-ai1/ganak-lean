"""Exercise configurable partition commands and inspect their counters."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from test_structural6 import cnf, plain
from stress_shared import models

def run(root,command,n,rows,args):
    p = root/"test.cnf"
    p.write_text(cnf(n,rows))
    proc = subprocess.run([".lake/build/bin/direct",command,p,"100000000",*args.split()],
                          text=True,capture_output=True,timeout=30)
    assert proc.returncode==0,(args,proc)
    answer,trace = proc.stdout.splitlines()
    assert answer==plain(models(n,rows).bit_count()),(args,answer,trace)
    tokens = trace.split()
    return dict(zip(tokens[::2],map(int,tokens[1::2])))

with TemporaryDirectory() as d:
    p = Path(d)
    s = run(p,"--prefix",8,[[1,2,3],[-1,4,5],[-1,6],[-1,7]],"1")
    assert s["prefixes"]==2 and s["hits"]==1 and s["queries"]==3,s
    print("Explicit indicator",s)
    rows = [[x,x+1] for x in range(1,12)]
    for trigger in ["decisions","components","conflicts"]:
        for cap in [0,1,128]:
            s = run(p,"--restart-cubes",12,rows,f"{trigger} 1 {cap}")
            assert s["completed"]==s["cubeSplits"]+1 and s["cubeRestarts"]<=cap,s
            if trigger=="decisions" and cap:
                assert s["cubeRestarts"]>0,s
            print(trigger,cap,s["cubeRestarts"],s["completed"])
