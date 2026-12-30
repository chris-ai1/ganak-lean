"""Combine independent solver options and cross-check exact outputs."""
from pathlib import Path
import argparse,random,json,time,subprocess,tempfile
from collections import Counter
from stress_conflicts import problem
from stress_shared import generate

def options(seed,j):
    r=random.Random(seed*35+j)
    fields=dict(stats=1,pre=r.getrandbits(1),advanced=r.getrandbits(1),
        compact=r.getrandbits(1),backbone=r.getrandbits(1),defer=r.getrandbits(1),
        indexed=r.getrandbits(1),bump=r.getrandbits(1),update=r.getrandbits(1),
        entries=r.choice([0,1,2,3,20000]),bytes=r.choice([0,320,4096,10000000]),
        first=r.choice([1,2,3,8,32]),cap=r.choice([2,4,8,64,256]),
        reduce=r.choice([0,1,2,4,16]),target=r.choice([0,1,5,50]),
        low=r.randrange(1,4),tier2=r.randrange(3,8),distill=r.choice([0,100,10000]),
        rank=r.choice(["none","td","adaptive","hyper","primal","frontier"]),
        score=r.choice(["activity","combined","live"]),
        restart=r.choice(["linear","luby","geometric","dynamic"]))
    if j==0:
        fields.update(pre=0,advanced=0,compact=0,backbone=0)
    if j==1:
        fields.update(pre=1,advanced=1,compact=1,backbone=1)
    return " ".join(f"{key}={value}" for key,value in fields.items())

def check(o,root,seed,stats):
    jobs=[]
    sources=[]
    for i in range(o.batch):
        k=seed+i
        if k%2:
            volume,want,source=problem(k)
        else:
            n,_,want,source=generate(k)
            volume=1<<n
        stats["assignments"]+=volume
        path=root/f"{i}.cnf"
        path.write_text(source)
        sources.append((path,want))
        for j in range(4):
            jobs.append((k,f"{path} {options(k,j)}",want))
    p=subprocess.run([o.binary,"--solve-batch"],text=True,capture_output=True,timeout=300,
        input="".join(line+"\n" for _,line,_ in jobs))
    assert p.returncode==0,(seed,p.returncode,p.stderr[:200])
    it=iter(p.stdout.splitlines())
    for k,line,want in jobs:
        got=next(it)
        assert got==want,(k,line,got,want)
        trace=next(it).split()
        d=dict(zip(trace[::2],map(int,trace[1::2])))
        assert d["used"]<=20000000000
        for key in ("learned","restarts","jumps","preserved","vivified","removed","evictions","definitions"):
            stats[key]+=d.get(key,0)
        stats["configured"]+=1
    assert next(it,None) is None
    p=subprocess.run([o.binary,"--batch"],text=True,capture_output=True,timeout=300,
        input="".join(f"{path} 20000000000 hybrid\n" for path,_ in sources))
    assert p.returncode==0,(seed,p.returncode,p.stderr[:100])
    got=p.stdout.splitlines()
    assert len(got)==len(sources)
    for i,(_,want) in enumerate(sources):
        assert got[i]==want,(seed+i,"hybrid",got[i],want)
        stats["hybrid"]+=1

def main(o):
    stats=Counter()
    seed=o.seed
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=".") as d:
        root=Path(d)
        f=root/"tiny.cnf"
        f.write_text("p cnf 2 1\n1 2 0\n")
        for bad in ["invalid=0","pre=2","rank=x","distill=-1","first=0","score","cap=0","restart=no"]:
            p=subprocess.run([o.binary,"--solve",f,bad],capture_output=True,timeout=60)
            assert p.returncode==2 and b"invalid setting" in p.stderr
        # Very short restarts plus immediate deletion once cycled on this
        # input. The retained reserve must let even this setting finish.
        _,want,source=problem(9914829)
        f.write_text(source)
        for limit in [0,1,128]:
            p=subprocess.run([o.binary,"--solve",f,*options(9914829,0).split(),
                "fuel=200000",f"restarts={limit}"],capture_output=True,text=True,timeout=60)
            assert p.returncode==0 and p.stdout.splitlines()[0]==want,(limit,p.stdout,p.stderr)
            keys=p.stdout.splitlines()[1].split()
            assert int(dict(zip(keys[::2],keys[1::2]))["restarts"])<=limit
        while True:
            check(o,root,seed,stats)
            seed+=o.batch
            elapsed=time.monotonic()-start
            print(json.dumps(dict(stats,next_seed=seed,seconds=round(elapsed,2))),flush=True)
            if elapsed>=o.seconds: break

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--binary",default=".lake/build/bin/direct")
    p.add_argument("--seconds",type=int,default=0)
    p.add_argument("--batch",type=int,default=24)
    p.add_argument("--seed",type=int,default=9912300)
    main(p.parse_args())
