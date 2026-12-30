"""Independent CLI cross-check of residual cache modes and stored queries."""
from pathlib import Path
import tempfile,subprocess,random,sys
exe=str(Path(sys.argv[1] if len(sys.argv)>1 else '.lake/build/bin/direct').resolve())
modes=['packed','uncached','tiny','defer','td','score','live','adaptive','frontier','hyper','primal']
def run(args,data=''):
 p=subprocess.run([exe,*args],input=data,text=True,capture_output=True,timeout=60)
 assert p.returncode==0,(args,p.stderr[:200],p.stdout[:200])
 return p.stdout.splitlines()
with tempfile.TemporaryDirectory(dir='.') as tmp:
 path=Path(tmp)/'input.cnf'
 dag=Path(tmp)/'graph.bdnnf'
 cases=0
 queries=0
 for seed in range(int(sys.argv[2]) if len(sys.argv)>2 else 40):
  r=random.Random(seed)
  n=r.randrange(4,10)
  rows=[[r.choice([-1,1])*r.randrange(1,n+1) for _ in range(r.randrange(2,5))] for j in range(r.randrange(2,4*n))]
  visible=[v for v in range(1,n+1) if r.randrange(4)!=0]
  def sat(m,x):return ((m>>(abs(x)-1))&1)==(x>0)
  valid=[m for m in range(2**n) if all(any(sat(m,x) for x in c) for c in rows)]
  mask=sum(1<<(v-1) for v in visible)
  proj={m&mask for m in valid}
  path.write_text(f'p cnf {n} {len(rows)}\nc p show '+ ' '.join(map(str,visible+[0]))+'\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in rows))
  expected=f'models {len(valid)} projections {len(proj)} real {len(proj)} imag 0'
  answers=run(['--batch'],''.join(f'{path} 200000000 {m}\n' for m in modes))
  assert len(answers)==len(modes),(seed,answers)
  for m,a in zip(modes,answers):
   assert a==expected,(seed,m,a,expected)
  cases+=len(modes)
  if seed%4==0:
   dag.unlink(missing_ok=True)
   run(['--compile-trail',str(path),str(dag)])
   commands=['count']
   targets=[f'{len(proj)} {len(proj)} 0']
   for k in [1,63,64,65,129]:
    groups=[]; satgroup=[]
    for j in range(k):
     ls=[r.choice([-1,1])*r.choice(visible) for _ in range(j%5)] if visible else []
     groups.append(' '.join(map(str,ls)))
     satgroup.append('sat' if any(all(sat(m,x) for x in ls) for m in valid) else 'unsat')
    commands.append('sat '+' | '.join(groups))
    targets.append(' '.join(satgroup))
    queries+=k
   commands.extend(f'full {k}' for k in range(len(proj)+1))
   result=run(['--read',str(dag)],'\n'.join(commands)+'\n')
   assert result[:len(targets)]==targets and result[-1]=='none',(seed,result[:1],targets[:1])
   got=set()
   for line in result[len(targets):-1]:
    lits=list(map(int,line.split()))
    assert lits[-1]==0 and len(lits)==n+1
    m=sum(1<<(x-1) for x in lits if x>0)
    assert m in valid and (m&mask) not in got
    got.add(m&mask)
   assert got==proj
  if seed%20==19:print('inputs',seed+1,'mode comparisons',cases,'sat queries',queries,flush=True)
 print('passed',cases,queries,flush=True)

