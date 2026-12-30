"""Ordered word examples and a reference evaluator that visits actual ranks.

The generator uses the expanded and folded families from Ganak's
tests/word_order.cpp. No Lean decoder or order-state caching in the oracle.
Run from lean/ after lake build direct.
"""
from itertools import permutations, product
from pathlib import Path
import random
import subprocess
import tempfile

BINARY = '.lake/build/bin/direct'
FUEL = 200_000_000


class Formula:
    def __init__(self):
        self.n = 0
        self.rows = []
        self.tags = []

    def fresh(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.rows.append(list(lits))

    def xor(self, a, b, z):
        for x, y in product((False, True), repeat=2):
            self.add(-a if x else a, -b if y else b, z if x != y else -z)

    def copy(self, a, b):
        self.add(-a, b)
        self.add(a, -b)

    def mismatch(self, i, r):
        return [-v if r >> k & 1 else v for k, v in enumerate(self.labels[i])]

    def forbid(self, a, b, x, y):
        self.add(*self.mismatch(a, x), *self.mismatch(b, y))

    def switch(self, i, j, rank=None):
        def difference(a, b):
            z = self.fresh()
            self.xor(a, b, z)
            return z

        base = self.mismatch(i, rank) if rank is not None else [
            difference(a, b) for a, b in zip(self.labels[i], self.labels[j])]
        if rank == 5:
            base = [-self.labels[i][0], -self.labels[i][2]]
        if j == 4 and not self.words[4]:
            tails = [-v for v in self.words[i]]
        elif self.compact and j in [3, 10]:
            tails = [v if j == 3 else -v for v in self.words[i]]
        else:
            tails = [difference(a, b) for a, b in zip(self.words[i], self.words[j])]
        t = self.fresh()
        self.tags.append(t)
        for v in base + tails:
            self.add(-v, t)
        self.add(*base, -t)

    def fold_guards(self):
        # Use the gate origin = AND(-tail), followed by base OR origin.
        # Negate all origins to test signed definitions.
        for t in self.tags:
            base, = [r for r in self.rows if -t in r]
            base = [v for v in base if v != -t]
            tails = [-next(v for v in r if v != t) for r in self.rows if t in r]
            tails = [v for v in tails if v not in base]
            assert len(tails) >= 2
            self.rows = [r for r in self.rows if -t not in r and t not in r]
            for z in tails:
                self.add(t, -z)
            self.add(-t, *tails)
            self.add(-t, *base)

    def dimacs(self, shuffle=0):
        rng = random.Random(shuffle)
        perm = list(range(1, self.n + 1))
        if shuffle:
            rng.shuffle(perm)
        perm = [0] + [v * (-1 if shuffle and i not in self.tags and rng.getrandbits(1)
                          else 1) for i, v in enumerate(perm, 1)]
        rows = [[perm[abs(x)] * (1 if x > 0 else -1) for x in r] for r in self.rows]
        if shuffle:
            for r in rows:
                rng.shuffle(r)
            rng.shuffle(rows)
        return f'p cnf {self.n} {len(rows)}\n' + ''.join(
            ' '.join(map(str, r)) + ' 0\n' for r in rows)


def example(width, compact=False, bits=3, constants=False):
    f = Formula()
    f.compact = compact
    f.labels = []
    for i in range(9 if compact else 10):
        label = [f.fresh() for _ in range(bits)]
        if i < 4:
            label[0], label[1] = label[1], label[0]
        f.labels.append(label)
        for x in range(1 << bits):
            if (x == 0 and i != 9) or x > 4:
                f.add(*f.mismatch(i, x))
    f.words = [[] if compact and (i == 3 or (i == 0 and not constants) or i >= 9)
               else [f.fresh() for _ in range(width)] for i in range(12)]
    if compact and not constants:
        f.words[0] = [-v for v in f.words[4]]
    for i in range(4):
        for j in list(range(i)) + ([] if compact else [9]):
            for x in range(1, 5):
                f.forbid(i, j, x, x)
        if compact and i == 3:
            f.add(*f.mismatch(i, 4))
        else:
            f.switch(i, 10, 4)
    if not compact:
        f.switch(9, 11, 0)
    for i, owner in enumerate([0, 1, 1, 2, 2], 4):
        for j in range(i):
            if j != owner:
                f.switch(i, j)
            else:
                for x in range(1, 5):
                    for y in range(1, x + 1):
                        f.forbid(i, j, x, y)
    for w in zip(*[f.words[i] for i in [0, 1, 2, 4, 5, 6, 7, 8]]):
        u, v, z, a, b, c, d, e = w
        if not compact:
            f.copy(u, -a)
        f.xor(b, c, v)
        if constants:
            f.add(u if u == f.words[0][0] else -u)
            f.add(-z if z == f.words[2][0] else z)
        else:
            f.add(-d, z)
            f.add(-e, z)
            f.add(d, e, -z)
    if not compact:
        for i in range(width):
            f.copy(f.words[3][i], f.words[9][i])
            f.copy(f.words[10][i], -f.words[11][i])
    return f


def recovery(width, blocked=False, bad_aux=False):
    f = Formula()
    f.compact = False
    f.labels = []
    for i in range(10):
        f.labels.append([f.fresh() for _ in range(4 if i == 3 else 3)])
        for x in [0, 6, 7] + (list(range(8, 16)) if i == 3 else []):
            f.add(*f.mismatch(i, x))
    f.words = [[] if i == 4 else [f.fresh() for _ in range(width)] for i in range(11)]
    for i in range(5):
        for j in range(i):
            for x in range(1, 6):
                f.forbid(i, j, x, x)
        if i == 3:
            f.add(*f.mismatch(i, 5))
        elif i == 4:
            f.add(-f.labels[i][0], -f.labels[i][2], f.words[10][0])
        else:
            f.switch(i, 10, 5)
    for i, owner in enumerate([0, 1, 1, 2, 2], 5):
        for j in range(i):
            if j != owner:
                f.switch(i, j)
            else:
                for x in range(1, 6):
                    for y in range(1, x + 1):
                        f.forbid(i, j, x, y)
    for i in ([0, 3] if bad_aux else [0]):
        v = f.fresh()
        for x in f.mismatch(i, 1):
            f.add(-x, v)
    if blocked:
        f.forbid(4, 5, 4, 4)
    for k in range(width):
        w = [xs[k] if xs else 0 for xs in f.words]
        f.copy(w[0], -w[5])
        f.xor(w[6], w[7], w[1])
        f.add(-w[8], w[2])
        f.add(-w[9], w[2])
        f.add(w[8], w[9], -w[2])
        f.copy(w[10], f.words[3][0])
    return f


def recovery_oracle(width, blocked):
    mask = (1 << width) - 1
    total = 0
    for order in permutations(range(5)):
        if order[-1] == 3:
            continue
        slots = [range(k) for k, op in enumerate(order) for _ in range([1, 2, 2, 0, 0][op])]
        for ranks in product(*slots):
            if blocked and order[-2:] == (4, 0) and ranks[-1] == 3:
                continue
            for source in range(1 << width):
                values = []
                index = iter(ranks)
                for op in order:
                    if op == 4:
                        val = mask
                    elif op == 3:
                        val = source
                    elif op == 0:
                        val = values[next(index)] ^ mask
                    else:
                        a, b = values[next(index)], values[next(index)]
                        val = a ^ b if op == 1 else a | b
                    values.append(val)
                total += values[-1] == (mask if source & 1 else 0)
    return total


def oracle(width, compact=False, constants=False, blocked=False, pin=None):
    mask = (1 << width) - 1
    total = 0
    for order in permutations(range(4)):
        slots = [range(k) for k, op in enumerate(order) for _ in range([1, 2, 2, 0][op])]
        for ranks in product(*slots):
            if blocked and order[-2:] == (1, 0) and ranks[-1] == 2:
                continue
            bitwise = not compact and not constants
            n = 0
            hit = False
            for source in range(1 if compact else 2 if bitwise else 1 << width):
                if bitwise:
                    mask = 1
                values = []
                index = iter(ranks)
                for op in order:
                    if op == 3:
                        val = source
                    elif op == 0:
                        val = values[next(index)] ^ mask
                        if constants:
                            val = 1
                    else:
                        a, b = values[next(index)], values[next(index)]
                        val = a ^ b if op == 1 else (mask ^ 1 if constants else a | b)
                    values.append(val)
                valid = values[-1] == (mask ^ source)
                hit |= valid and pin == source
                n += valid
            # Each bit of an unfixed source can independently take any
            # satisfying one-bit value for this same rank assignment.
            if pin is not None:
                total += n**(width-1) * hit
            else:
                total += n**width if bitwise else n
    return total


def check(path, data, want, fuel=FUEL):
    path.write_text(data)
    p = subprocess.run([BINARY, path, str(fuel), 'wordtrace'], text=True, capture_output=True)
    if want is None:
        assert (p.returncode, p.stdout.strip()) == (1, 'declined'), p
        return
    lines = p.stdout.splitlines()
    assert p.returncode == 0 and lines[0] == f'models {want} projections {want} real {want} imag 0', (p, want)
    fields = lines[1].split()
    return dict(zip(fields[::2], map(int, fields[1::2])))


def suite(path):
    for w in [1, 2, 3, 4]:
        for compact in [False, True]:
            f = example(w, compact, 3 + w % 3)
            z = oracle(w, compact)
            for seed in [0, 123 + w, 465 + w]:
                info = check(path, f.dimacs(seed), z)
                assert info['drivers'] == 4 and info['compact'] == compact
                assert info['width'] == w and info['words'] > 0 and info['states'] > 0
            f.n += 2
            check(path, f.dimacs(), 4*z)
            f.copy(f.fresh(), f.fresh())
            f.xor(f.fresh(), f.fresh(), f.fresh())
            check(path, f.dimacs(), 32*z)
    for w in [1, 3, 10]:
        for pin in [0, 1]:
            f = example(w)
            f.add(f.words[9 + 2*pin][0] * (1 if pin else -1))
            check(path, f.dimacs(111 + w), oracle(w, pin=pin))
    for w in [3, 10]:
        f = example(w)
        # Neither output has a complete local definition until a truth
        # region has been selected. In each region one forces the other.
        a, u = f.words[4][0], f.words[0][0]
        f.rows.remove([-u, -a])
        f.rows.remove([u, a])
        v = f.fresh()
        f.add(a, u)
        f.add(-a, -v)
        f.copy(u, v)
        info = check(path, f.dimacs(126 + w), oracle(w))
        assert info['propagated'] == 1
        del f.rows[-2]
        check(path, f.dimacs(), None)
    for w in [9, 17, 64, 128]:
        info = check(path, example(w).dimacs(120 + w), oracle(w))
        assert info['nodes'] >= 2 + 2*w
    check(path, example(129).dimacs(), None)
    for compact in [False, True]:
        f = example(4, compact)
        f.fold_guards()
        check(path, f.dimacs(751), oracle(4, compact))
        f = example(3, compact)
        f.forbid(4, 1, 3, 3)
        check(path, f.dimacs(753), oracle(3, compact, blocked=True))
        # An unsupported earlier-rank asymmetry cannot be erased.
        f.forbid(4, 1, 2, 2)
        check(path, f.dimacs(755), None)
    for w in [2, 3, 4]:
        for blocked in [False, True]:
            f = recovery(w, blocked)
            want = recovery_oracle(w, blocked)
            for seed in [0, 379 + w]:
                details = check(path, f.dimacs(seed), want)
                assert details['restored'] == 1
        check(path, recovery(w, bad_aux=True).dimacs(), None)
        f = recovery(w)
        del f.rows[-2:]
        check(path, f.dimacs(), None)
    f = example(2, True, 4, True)
    assert oracle(2, True, True) == 12
    details = check(path, f.dimacs(), 12)
    check(path, f.dimacs(), 12, details['used'])
    check(path, f.dimacs(), None, details['used'] - 1)
    f = example(2)
    # Reverse all indicator coordinates. The count is unchanged.
    f.rows = [[-x if abs(x) in f.tags else x for x in r] for r in f.rows]
    check(path, f.dimacs(774), oracle(2))
    check(path, f.dimacs(), None, 0)
    check(path, f.dimacs(), None, 100000)
    check(path, 'c p show 1 0\n' + f.dimacs(), None)
    check(path, 'c p weight 1 2 0\n' + f.dimacs(), None)
    check(path, 'p cnf 100 1\n1 2 0\n', None)
    # A rank bit cannot double as an extra guard. This bit has to be
    # false in the domain, yet the new implication forces it true.
    bad = example(1, bits=4)
    a, b, z = [bad.fresh() for _ in range(3)]
    bad.add(a)
    bad.add(-b)
    bad.xor(a, b, z)
    bad.add(-z, bad.labels[4][3])
    check(path, bad.dimacs(), None)
    f.rows.pop(next(j for j, r in enumerate(f.rows) if len(r) == 3 and
                    f.words[10][0] in r and f.words[0][0] in r))
    check(path, f.dimacs(), None)
    print('ordered-word tests passed')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as root:
        suite(Path(root) / 'word.cnf')
