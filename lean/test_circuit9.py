"""Round 9 circuit counters. Independent exhaustive and closed-form oracles."""
from itertools import product, combinations
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import subprocess
import sys

rng = Random(23090)
exe = ".lake/build/bin/direct"
fuel = 300_000_000


def expected(full, shown, mass=None):
    if mass is None:
        mass = shown
    if isinstance(mass, complex):
        real, imag = int(mass.real), int(mass.imag)
    else:
        real, imag = mass, 0
    return f"models {full} projections {shown} real {real} imag {imag}"


def brute(n, rows, shown, weights):
    full, images, total = 0, set(), 0
    for word in product((False, True), repeat=n):
        if not all(any(word[abs(x)-1] == (x > 0) for x in c) for c in rows):
            continue
        full += 1
        key = tuple(word[v-1] for v in shown)
        if key in images:
            continue
        images.add(key)
        price = 1
        for v, bit in zip(shown, key):
            price *= weights.get(v if bit else -v, 1)
        total += price
    return expected(full, len(images), total)


def cnf(n, rows, shown=None, weights=None):
    data = [f"p cnf {n} {len(rows)}"]
    if shown is not None:
        data.append("c p show " + " ".join(map(str, shown)) + " 0")
    for x, val in (weights or {}).items():
        data.append(f"c p weight {x} {int(val.real)}{int(val.imag):+d}i 0")
    data.extend(" ".join(map(str, row)) + " 0" for row in rows)
    return "\n".join(data) + "\n"


def conjunction(a, b, z):
    return [[z, -a, -b], [-z, a], [-z, b]]


def xor(a, b, z):
    return [[a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]]


def labels(m, k, tree):
    n = m*(k+1)
    rows = []
    for a in range(1, m+1):
        choices = [a+j*m for j in range(1,k+1)]
        rows.append([-a, *choices])
        rows.extend([a, -h] for h in choices)
        rows.extend([-x, -y] for x,y in combinations(choices, 2))
    for j in range(1, k+1):
        layer = list(range(j*m+1, j*m+m+1))
        while tree and len(layer) > 2:
            x,y = layer.pop(0),layer.pop(0)
            n += 1
            rows.extend(conjunction(-x,-y,-n))
            layer.append(n)
        rows.append(layer)
    full = sum((-1)**i * comb(k,i) * (1+k-i)**m for i in range(k+1))
    images = 2**m - sum(comb(m,i) for i in range(k))
    return cnf(n, rows, range(1,m+1)), expected(full,images)


def run():
    with TemporaryDirectory(dir=".") as d:
        jobs, wants = [], []

        def check(mode, content, want, budget=fuel):
            p = Path(d)/f"{len(jobs)}.cnf"
            p.write_text(content)
            jobs.append(f"{p} {budget} {mode}\n")
            wants.append(want)

        for m in [10, 24, 96]:
            for k in [2,3,4]:
                check("separator", *labels(m,k,False))
        for k in [2,3,4]:
            check("separator", *labels(24,k,True))
        for _ in range(120):
            n = rng.randrange(3,9)
            shown = [v for v in range(1,n+1) if rng.getrandbits(1)]
            weights = {s*v:complex(rng.randrange(-2,3),rng.randrange(-2,3))
                       for v in range(1,n+1) for s in (-1,1)}
            rows = [[rng.choice([-1,1])*rng.randrange(1,n+1) for _ in range(rng.randrange(1,5))]
                    for _ in range(rng.randrange(2,13))]
            check("separator",cnf(n,rows,shown,weights),brute(n,rows,shown,weights))
        for m in [1, 2, 20, 70]:
            rows = []
            for j in range(1,m+1):
                rows += conjunction(2*j-1,2*j,2*m+j)
            prev = 2*m+1
            for j in range(2,m+1):
                rows += xor(prev,2*m+j,3*m+j-1)
                prev = 3*m+j-1
            for sign in (-1,1):
                full = 2**(2*m-1)-sign*2**(m-1)
                check("quadratic",cnf(prev,rows+[[sign*prev]]),expected(full,full))
        # Each row has its own word X and all rows share the same Y.
        # The zero common word needs separate treatment for the two RHSs.
        m,k = 24,8
        roots = (m+1)*k
        for odd in (False,True):
            rows = []
            n = roots
            for j in range(m):
                terms = []
                for t in range(k):
                    n += 1
                    rows += conjunction(t+1,(j+1)*k+t+1,n)
                    terms.append(n)
                prev = terms[0]
                for x in terms[1:]:
                    n += 1
                    rows += xor(prev,x,n)
                    prev = n
                rows.append([prev if odd and j==0 else -prev])
            full = (2**k-1)*2**(m*(k-1)) + (0 if odd else 2**(m*k))
            check("quadratic",cnf(n,rows),expected(full,full))
        for _ in range(60):
            def sign(x):
                return x*rng.choice([-1,1])
            rows = conjunction(sign(1),sign(2),5) + conjunction(sign(2),sign(3),6)
            rows += xor(5,6,7) + conjunction(sign(7),sign(4),8)
            rows += [[sign(8),sign(1)],[sign(5),sign(3)]]
            shown = list(range(1,5))
            weights = {s*v:complex(rng.randrange(-2,3),rng.randrange(-2,3))
                       for v in shown for s in (-1,1)}
            check("quadratic",cnf(8,rows,shown,weights),brute(8,rows,shown,weights))
        # Observe products without observing their inputs. False and
        # true images have different numbers of extensions.
        for key in range(1,8):
            rows = conjunction(1,2,4) + conjunction(-2,3,5) + xor(4,5,6)
            shown = [4+j for j in range(3) if key>>j&1]
            weights = {s*v:complex(s*v,s) for v in shown for s in (-1,1)}
            check("quadratic",cnf(6,rows,shown,weights),brute(6,rows,shown,weights))
        # Signed aliases, extra hidden witnesses, and an at-most-two ball.
        for center in range(16):
            rows = [[-5,9],[6,-10],[9,10]]
            for j in range(4):
                x = -(j+1) if center >> j & 1 else j+1
                rows.extend([[5+j,-x],[-5-j,x]])
            rows.extend([-a,-b,-c] for a,b,c in combinations(range(5,9),3))
            weights = {s*v:complex(rng.randrange(-2,3),rng.randrange(-2,3))
                       for v in range(1,5) for s in (-1,1)}
            check("distance",cnf(10,rows,range(1,5),weights),
                  brute(10,rows,range(1,5),weights))
        for n in [12,16]:
            xs = [j if 0xabcdef >> (j-1)&1 else -j for j in range(1,n+1)]
            h = n+1
            rows = [[h,h+1]] + [[h,-a,-b] for a,b in combinations(xs,2)]
            rows += [[-h]+[x for x in xs if x!=j] for j in xs]
            check("distance",cnf(n+2,rows,range(1,n+1)),expected(2**(n+1)-n-1,2**n))
        for mode in ["quadratic","separator","distance"]:
            check(mode,cnf(2,[[1,2]]),"declined",1)
        out = subprocess.check_output([exe,"--batch"],text=True,input="".join(jobs),timeout=300)
        lines = out.splitlines()
        assert len(lines)==len(wants), (len(lines),len(wants))
        for j,(got,want) in enumerate(zip(lines,wants)):
            assert got==want,(j,got,want,(Path(d)/f"{j}.cnf").read_text()[:1000])
        print(len(lines),"circuit9 CLI cases passed")


def fuzz():
    """Signed weights with partially hidden inputs. Score only strict accepts."""
    gen = Random(23090)
    with TemporaryDirectory(dir=".") as d:
        paths, answers = [], []
        for k in range(1200):
            n = gen.randrange(2,9)
            shown = [v for v in range(1,n+1) if gen.randrange(2)]
            rows = [[gen.choice([-1,1])*gen.randint(1,n) for _ in range(gen.randint(1,4))]
                    for _ in range(gen.randint(2,12))]
            if k%4 == 0:
                shown = list(range(1,n+1))
            weights = {s*v:complex(gen.randint(-1,1),gen.randint(-1,1))
                       for v in shown[:3] for s in (-1,1)}
            p = Path(d)/f"{k}.cnf"
            p.write_text(cnf(n,rows,shown,weights))
            paths.append(p)
            answers.append(brute(n,rows,shown,weights))
        for mode in ["separator","quadratic","distance"]:
            jobs = "".join(f"{p} {fuel} {mode}\n" for p in paths)
            out = subprocess.check_output([exe,"--batch"],text=True,input=jobs,timeout=300).splitlines()
            assert len(out) == len(answers)
            for p,got,want in zip(paths,out,answers):
                if got != "declined":
                    assert got==want,(mode,p,got,want,p.read_text())
            n = len(out) - out.count("declined")
            assert n >= {"separator":1200,"quadratic":400,"distance":1000}[mode]
            print(mode,n,"/1200 accepted; all match exhaustive counts",flush=True)


if __name__ == "__main__":
    run()
    if "--random" in sys.argv:
        fuzz()
