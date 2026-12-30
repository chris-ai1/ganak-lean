"""Run from lean/ after lake build direct."""
from pathlib import Path
import subprocess, re, sys
from fractions import Fraction
binary = ".lake/build/bin/direct"
fixtures = {}
for path in sorted(Path("../tests/cnf-files").glob("*.cnf")):
    expected = set(map(Fraction,re.findall(r"exact arb (?:int|frac) ([-0-9/]+)\$",path.read_text())))
    if expected:
        assert len(expected)==1, (path, expected)
        fixtures[path] = expected.pop()
modes = sys.argv[1:] or "hybrid tuned distill remainder blocked hyper primal adaptive reduce cut score live defer frontier packed compact backbone td uncached luby dynamic geometric guided shared trail tiny auto plain pre learn search eliminate compose cubes".split()
assert fixtures
passed = 0
for mode in modes:
    batch = "".join(f"{p} 200000000 {mode}\n" for p in fixtures)
    proc = subprocess.run([binary,"--batch"], input=batch, text=True, capture_output=True, timeout=120)
    lines = proc.stdout.splitlines()
    assert proc.returncode==0 and len(lines)==len(fixtures), (mode,len(lines),proc.stderr)
    bad = []
    for (p,n),line in zip(fixtures.items(),lines):
        if line.endswith(f" real {n} imag 0"):
            passed += 1
        else:
            bad.append((p.name,str(n),line))
    print(mode, len(fixtures)-len(bad),"/",len(fixtures),*bad,flush=True)
total = len(modes)*len(fixtures)
print("Upstream counts",passed,"/",total)
assert passed==total
