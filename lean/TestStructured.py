#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Exact structured regressions for the compiled Direct DIMACS CLI.
Run python3 TestStructured.py --count 256 after lake build direct.
"""
import argparse, functools, math, random, subprocess, tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path


def gate(t,a,b):
    return [[-t,a,b],[t,-a],[t,-b]]


def family(seed,rng):
    kind=seed%10
    k=rng.randint(2,4)
    if kind==0:
        k=rng.randint(2,6)
        hidden=list(range(1,2*k,2))
        return 2*k,[[h,h+1] for h in hidden]+[hidden],[h+1 for h in hidden]
    if kind==1:
        hs=list(range(1,3*k,3))
        rows=[[h,h+1] for h in hs]+[[-h,h+2] for h in hs]+[hs]
        return 3*k,rows,[j for j in range(1,3*k+1) if j not in hs]
    if kind==2:
        ts=list(range(2*k+1,3*k+1))
        rows=[[-2*j-1,-2*j-2] for j in range(k)]
        for j,t in enumerate(ts):
            rows.extend(gate(t,2*j+1,2*j+2))
        return 3*k,rows+[ts],list(range(1,2*k+1))
    if kind==3:
        rows=gate(-5,-1,2)+gate(6,3,-4)+gate(-7,-5,6)+[[-7,8],[1,-3]]
        return 8,rows,[1,2,3,4,8]
    if kind==4:
        return 9,[[-1,-2],[1,2],[3]]+gate(4,1,5)+[[6,7],[-6,8]],[1,2,3,5,7,8,9]
    if kind==5:
        return 7,gate(5,1,2)+gate(-6,3,4)+[[5,-6,7],[1,3],[-1,4]],[2,4,5,6,7]
    if kind==6:
        return 9,[[1,2],[2,3],[-3,4],[4,-5],[5,6],[6,7],[-7,8]],[2,4,6,8,9]
    if kind==7:
        return 5,[[1,2]]*70+[[-1,3],[2,4],[-3,4,5]],[2,3,4]
    if kind==8:
        return 6,[[1,2],[-1,3],[2,-3],[-4,-5],[4,6],[5,-6]],[1,2,4,5]
    return 7,[[1,2],[-1,3],[-2,3],[4,5],[6,-7]]+([[-3]] if seed%20==9 else []),[1,2,3,4,7]


def plus(a,b): return a[0]+b[0],a[1]+b[1]
def times(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k): return a[0]*k,a[1]*k
def gaussian(rng): return (rng.randint(-3,4),rng.randint(-2,2)),rng.choice([1,2,3,5,7])


def render(pair):
    (re,im),d=pair
    sign='+' if im>=0 else '-'
    return f'{re}/{d} {sign} {abs(im)}/{d}i 0'


@functools.lru_cache(maxsize=16)
def columns(n):
    mask=(1<<(1<<n))-1
    cols={v:mask//((1<<(1<<(v-1)))+1) for v in range(1,n+1)}
    return mask,{x:mask^cols[x] for x in cols}|{-x:cols[x] for x in cols}


def oracle(n,rows,shown,prices,multiplier,audit):
    models,cols=columns(n)
    for row in rows:
        satisfied=0
        for x in row: satisfied|=cols[x]
        models&=satisfied
    images=models
    for v in range(1,n+1):
        if v not in shown:
            images=(images|(images>>(1<<(v-1))))&cols[-v]
    if audit:
        show_mask=sum(1<<(v-1) for v in shown)
        actual=[a for a in range(1<<n) if all(
            any(bool(a&(1<<(abs(x)-1)))==(x>0) for x in row) for row in rows)]
        assert models==sum(1<<a for a in actual)
        assert images==sum(1<<a for a in {a&show_mask for a in actual})
    order=sorted(shown,reverse=True)

    def visit(bits,j):
        if not bits: return 0,0
        if j==len(order): return 1,0
        v=order[j]
        width=1<<(v-1)
        low,high=bits&((1<<width)-1),bits>>width
        neg,pos,_=prices[v]
        if low==high: return times(plus(neg,pos),visit(low,j+1))
        return plus(times(neg,visit(low,j+1)),times(pos,visit(high,j+1)))

    z=times(multiplier[0],visit(images,0))
    d=multiplier[1]*math.prod(prices[v][2] for v in shown)
    if audit:
        direct=(0,0)
        for a in {a&show_mask for a in actual}:
            t=multiplier[0]
            for v in shown: t=times(t,prices[v][(a>>(v-1))&1])
            direct=plus(direct,t)
        assert z==direct
    return models.bit_count(),images.bit_count(),Fraction(z[0],d),Fraction(z[1],d)


def generate(seed):
    rng=random.Random(seed)
    n,rows,visible=family(seed,rng)
    ids=list(range(1,n+1))
    rng.shuffle(ids)
    signs=[rng.choice([1,-1]) for _ in ids]

    def rename(x):
        j=abs(x)-1
        return signs[j]*ids[j]*(1 if x>0 else -1)

    rows=[[rename(x) for x in row] for row in rows]
    if seed%13==0: rows.extend([rows[0].copy(),[1,-1,2],[3,3,-3]])
    for r in rows: rng.shuffle(r)
    rng.shuffle(rows)
    shown=[abs(rename(x)) for x in visible]
    original=shown.copy()
    variant=(seed//10)%12
    if variant==1: shown=ids.copy()
    elif variant==2: shown=[]
    elif variant in [3,4]: shown=[j for j in ids if rng.randrange(2)]
    elif variant==5: shown+=shown
    weighted=variant!=6
    lines=[f'p cnf {n} {len(rows)}']
    if variant!=1: lines.append('c p show '+' '.join(map(str,shown+[0])))
    prices={}
    multiplier=gaussian(rng) if weighted else ((1,0),1)
    if weighted: lines.append('c MUST MULTIPLY BY '+render(multiplier))
    for j in ids:
        if not weighted:
            prices[j]=(1,0),(1,0),1
            continue
        lo,hi=gaussian(rng),gaussian(rng)
        if variant==7: hi=lo
        if seed%10 in [0,4,6] and j==original[-1] and variant in [0,8,9]:
            lo,hi=((3,-2),5),((-3,2),5)
        if variant==10:
            lines.append(f'c p weight {j} '+render(hi))
            (a,b),d=hi
            lo=((d-a,-b),d)
        else:
            if variant==11: lines.append(f'c p weight {-j} '+render(gaussian(rng)))
            lines.append(f'c p weight {-j} '+render(lo))
            lines.append(f'c p weight {j} '+render(hi))
        d=math.lcm(lo[1],hi[1])
        prices[j]=scale(lo[0],d//lo[1]),scale(hi[0],d//hi[1]),d
    lines.extend(' '.join(map(str,r+[0])) for r in rows)
    expected=oracle(n,rows,set(shown),prices,multiplier,seed%127==0)
    return '\n'.join(lines)+'\n',expected,n


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--binary',default='.lake/build/bin/direct')
    parser.add_argument('--count',default=256,type=int)
    parser.add_argument('--first-seed',default=1,type=int)
    parser.add_argument('--modes',nargs='+',default=['hybrid','compact','cut','remainder','blocked'])
    parser.add_argument('--fuel',type=int,default=20000000000)
    args=parser.parse_args()
    stats=Counter()
    end=args.first_seed+args.count
    for first in range(args.first_seed,end,64):
        with tempfile.TemporaryDirectory(dir='.') as tmp:
            commands=[]
            for seed in range(first,min(end,first+64)):
                src,expected,n=generate(seed)
                path=Path(tmp,f'{seed}.cnf')
                path.write_text(src)
                stats.update(cases=1,assignments=1<<n,sat=int(expected[0]>0),
                             zeroMassSat=int(expected[0]>0 and not any(expected[2:])),
                             nonzeroImaginary=int(bool(expected[3])))
                for mode in args.modes:
                    commands.append((f'{path} {args.fuel} {mode}',expected,seed))
            p=subprocess.run([args.binary,'--batch'],input=''.join(c+'\n' for c,_,_ in commands),
                             text=True,capture_output=True,timeout=180)
            assert p.returncode==0 and not p.stderr and len(p.stdout.splitlines())==len(commands),(first,p.stderr,p.stdout[-150:])
            for (cmd,expected,seed),answer in zip(commands,p.stdout.splitlines()):
                a=answer.split()
                assert a[::2]==['models','projections','real','imag'],(cmd,answer)
                got=int(a[1]),int(a[3]),Fraction(a[5]),Fraction(a[7])
                assert expected==got,(cmd,expected,got,generate(seed)[0])
                stats.update(answers=1)
        if stats['cases']%512==0 or first+64>=end:
            print(f'nextSeed={min(first+64,end)}',dict(stats),flush=True)


if __name__=='__main__': main()
