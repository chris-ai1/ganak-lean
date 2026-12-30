"""One resident database, many cubes, brute-force projection and core checks."""
import argparse, json, random, subprocess, tempfile, time
from collections import Counter
from pathlib import Path
from stress_shared import generate, columns, expected

def run(binary,path,jobs):
    cmd="".join(" ".join([op,*map(str,ls)])+"\n" for op,ls in jobs)
    p=subprocess.run([binary,"--incremental",path],input=cmd,capture_output=True,
                     text=True,timeout=240)
    out=p.stdout.splitlines()
    assert p.returncode==0 and len(out)==len(jobs),(p.returncode,p.stderr[:250],out[-2:])
    return out

def stats(line):
    xs=line.split()
    return dict(zip(xs[::2],map(int,xs[1::2])))

def check_core(value,ls,live):
    if live(ls):
        assert value=="sat", (value,ls)
        return
    xs=list(map(int,value.split()))
    assert xs.pop()==0
    assert set(xs)<=set(ls) and not live(xs)
    for i in range(len(xs)):
        assert live(xs[:i]+xs[i+1:]),(ls,xs)

def fixture(binary,root):
    path=root/"replay.cnf"
    path.write_text("p cnf 4 2\n-1 -3 4 0\n-1 -3 -4 0\n")
    answers=[x for x in range(16) if x&5!=5]
    def live(ls):
        return {v for v in answers if all(bool(v & 1<<(abs(x)-1))==(x>0) for x in ls)}
    r=random.Random(9203)
    jobs=[("count",[1,2,3])]
    for j in range(90):
        ls=[x*r.choice([-1,1]) for x in r.sample(range(1,5),j%4+1)]
        jobs.append(("count",ls))
        if j%7==0:
            jobs.append(("core",ls))
    jobs.extend([("count",[]),("count",[]),("stats",[])])
    out=run(binary,path,jobs)
    for (op,ls),value in zip(jobs,out):
        if op=="core":
            check_core(value,ls,live)
        elif op=="count":
            n=len(live(ls))
            assert value==f"models {n} projections {n} real {n} imag 0",(ls,value,n)
    print("replay",out[-1],flush=True)

def test(binary,path,seed):
    n,valid,want,source=generate(seed)
    path.write_text(source)
    _,cols=columns(n)
    def live(ls):
        result=valid
        for x in ls:
            result &= cols[x]
        return result
    def read(z):
        a,b,c=z
        return int(a.split('/')[0]),int(c.split('/')[0])*(-1 if b=="-" else 1)
    lines=source.splitlines()
    shown=list(map(int,lines[1].split()[3:-1]))
    scale=read(lines[2].split()[4:-1])
    prices={int(row[3]):read(row[4:-1]) for row in (l.split() for l in lines[3:3+2*n])}
    r=random.Random(seed+1)
    jobs=[("count",[]),("count",[0]),("sat",[n+1]),("core",[1,-1,1])]
    for k in range(24):
        ls=[v*r.choice([-1,1]) for v in r.sample(range(1,n+1),k%min(n,7))]
        if k%4==0 and ls:
            ls.append(r.choice(ls))
        jobs.extend([("count",ls),("sat",ls),("core",ls)])
    jobs.extend([("count",[]),("stats",[]),("reset",[]),("count",[])])
    out=run(binary,path,jobs)
    assert out[0]==out[-4]==out[-1]==want
    assert out[1:3]==["invalid query","invalid query"] and out[-2]=="ok"
    for (op,ls),value in zip(jobs[3:-4],out[3:-4]):
        if op=="count":
            ans=expected(live(ls),shown,prices,scale)
            assert ans==value,(seed,ls,ans,value)
        elif op=="sat":
            assert value==("sat" if live(ls) else "unsat")
        else:
            check_core(value,ls,live)
    return stats(out[-3])

def main(o):
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=".") as d:
        root=Path(d)
        if not o.skip_fixture:
            fixture(o.binary,root)
        seed=o.seed
        totals=Counter()
        while True:
            for j in range(o.batch):
                totals.update(test(o.binary,root/"case.cnf",seed+j))
            seed+=o.batch
            elapsed=time.monotonic()-start
            print(json.dumps({k:totals[k] for k in ("calls","learned","hits","replays","restarts")} |
                dict(next_seed=seed,seconds=round(elapsed,2))),flush=True)
            if elapsed>=o.seconds:
                break

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--binary",default=".lake/build/bin/direct")
    p.add_argument("--seconds",type=int,default=0)
    p.add_argument("--seed",type=int,default=129000)
    p.add_argument("--batch",type=int,default=20)
    p.add_argument("--skip-fixture",action="store_true")
    main(p.parse_args())
