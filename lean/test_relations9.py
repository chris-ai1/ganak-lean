"""Strict relation routes. Run after lake build direct, from lean/."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import random
import re
import subprocess
import tempfile

from stress_shared import models

rng = random.Random(42407)
exe = ".lake/build/bin/direct"
fuel = 400_000_000


def scramble(n, rows):
    names = [rng.choice((-i, i)) for i in range(1, n+1)]
    rng.shuffle(names)
    result = []
    for row in rows:
        renamed = [names[abs(x)-1] * (1 if x > 0 else -1) for x in row]
        rng.shuffle(renamed)
        result.append(renamed)
    rng.shuffle(result)
    return result


def subsets(m, q):
    groups = [list(range(1+i*q, 1+(i+1)*q)) for i in range(m)]
    edges = list(combinations(range(q), 2))
    for i in range(q, m):
        edges.extend((i, j) for j in range(max(1, q-4)))
        if (i-q) % 2:
            edges.append((i, i-1))
    return groups + [[-x, -y] for i, j in edges for x, y in zip(groups[i], groups[j])]


def grid(q, h, style, clues=()):
    rows = []
    def v(i, j, a):
        return 1+(i*q+j)*q+a

    def add(c, cell):
        if style == "explicit" or cell == (style == "layers"):
            rows.append(c)
        if style == "explicit" or cell == (style == "compact"):
            rows.extend([-x, -y] for x, y in combinations(c, 2))

    for i in range(q):
        for j in range(q):
            add([v(i, j, a) for a in range(q)], True)
            add([v(i, a, j) for a in range(q)], False)
            add([v(a, i, j) for a in range(q)], False)
            if h:
                w = q//h
                add([v(i//h*h+a//w, i%h*w+a%w, j) for a in range(q)], False)
    for i, j, x in clues:
        rows.append([v(i, j, abs(x)-1)*(1 if x > 0 else -1)])
    return rows


def latin_oracle(q, h):
    # Enumerate row permutations without decoding a CNF or fixing any label.
    orders = list(permutations(range(1, q+1)))
    def extend(rows):
        if len(rows) == q:
            yield rows
            return
        for row in orders:
            if any(row[j] == prev[j] for j in range(q) for prev in rows):
                continue
            if h:
                w = q//h
                if any(set(row[j:j+w]) & set(prev[j:j+w]) for j in range(0, q, w)
                       for prev in rows[len(rows)//h*h:]):
                    continue
            yield from extend(rows+[row])
    return list(extend([]))


def paired_subsets():
    # A four-clique followed by two residual pairs and one isolated
    # row. Their restrictions still depend on the same global names.
    q = 4
    rows = subsets(9, q)
    masks = []
    for i in range(9):
        mask = rng.randrange(1, 16) if i else 15
        masks.append(mask)
        rows[i] = [v for j, v in enumerate(rows[i]) if mask & (1 << j)]
    total = 0
    for names in permutations(range(q)):
        if not all(masks[j] & (1 << a) for j, a in enumerate(names)):
            continue
        choices = [[m for m in range(1, 16) if not m & (1 << names[0]) and m & mask]
                   for mask in masks]
        z = len(choices[8])
        for i in (4, 6):
            z *= sum(not x & y for x in choices[i] for y in choices[i+1])
        total += z
    return rows, total


def asymmetric_grid(answers, k):
    # The two row groups have different column conflict graphs. In
    # particular there is no rectangular box decomposition to assume.
    extras = [(0, 0, 1, 1), (0, 1, 1, 0)]
    if k % 3:
        extras += [(2, 1, 3, 2), (2, 2, 3, 1)]
    if k % 3 == 2:
        extras += [(2, 0, 3, 3), (2, 3, 3, 0)]
    clues = [(0, 0, rng.choice((-1, 1))*rng.randint(1, 4)),
             (1, 1, rng.choice((-1, 1))*rng.randint(1, 4))]
    rows = grid(4, 0, "layers", clues)
    for i, j, r, c in extras:
        for a in range(1, 5):
            rows.append([-((4*i+j)*4+a), -((4*r+c)*4+a)])
    total = sum(all(sol[i][j] != sol[r][c] for i, j, r, c in extras)
                and all((sol[i][j] == abs(x)) == (x > 0) for i, j, x in clues)
                for sol in answers)
    return rows, total


def batch(jobs):
    data = "".join(f"{path} {work} {mode}\n" for path, work, mode in jobs)
    return subprocess.check_output([exe, "--batch"], input=data, text=True, timeout=300).splitlines()


def expected(z):
    return f"models {z} projections {z} real {z} imag 0"


def main(root):
    jobs, wants = [], []
    def case(n, rows, mode, want, *, extra="", work=fuel):
        path = root / f"{len(jobs)}.cnf"
        path.write_text(f"p cnf {n} {len(rows)}\n"+extra +
                        "".join(" ".join(map(str, row))+" 0\n" for row in rows))
        jobs.append((path, work, mode))
        wants.append(want)
        return path

    # Optional coordinates omitted from covers are still Boolean choices.
    # An altered edge may break a layer. Any accepted result must be exact.
    for seed in range(180):
        rows = subsets(5, 3)
        for i in range(1, 5):
            rows[i] = rng.sample(rows[i], rng.randint(1, 3))
        if seed % 3 == 0:
            rows.pop(rng.randrange(5, len(rows)))
        rows = scramble(15, rows)
        case(15, rows, "anchor", ("optional", models(15, rows).bit_count()))

    for seed in range(90):
        rows = subsets(5, 3)
        for _ in range(seed % 4):
            rows.append([rng.choice((-1, 1))*rng.randint(1, 9)])
        if seed % 2:
            rows.extend([rows[1], rows[-1][::-1]])
        rows = scramble(15, rows)
        case(15, rows, "anchor", models(15, rows).bit_count())

    # All clauses here are binary. Repeated conflict literals decide
    # the orientation, including after signed variable renaming.
    for k in range(12):
        n = 6+2*(k % 2)
        rows = scramble(n, subsets(n//2, 2))
        case(n, rows, "anchor", models(n, rows).bit_count())

    anchor_path = case(500, scramble(500, subsets(50, 10)), "anchor", factorial(10)*50**20)
    for q, h in [(3, 0), (4, 0), (4, 2)]:
        answers = latin_oracle(q, h)
        for style in ["layers", "explicit", "compact"]:
            for k in range(10):
                clues = [(0, j, rng.choice((-1, 1))*rng.randint(1, q)) for j in range(k%(q+1))]
                count = sum(all((sol[i][j] == abs(x)) == (x > 0) for i, j, x in clues)
                            for sol in answers)
                rows = scramble(q**3, grid(q, h, style, clues))
                for mode in ["transfer", "anchor"]:
                    case(q**3, rows, mode, count)
        # Nonadjacent pinned cells require the general anchor solver.
        clues = [(0, 0, 1), (q-1, q-1, -2)]
        count = sum(sol[0][0] == 1 and sol[-1][-1] != 2 for sol in answers)
        rows = scramble(q**3, grid(q, h, "layers", clues))
        case(q**3, rows, "anchor", count)
        case(q**3, rows, "transfer", "declined")

    # Irregular cover incidence. Each diagonal adds q disjoint covers
    # over q cells and is locally tight, even though its cells now occur
    # more often than the remaining cells.
    answers = latin_oracle(4, 0)
    for diagonals in [[range(4)], [range(4), range(3, -1, -1)]]:
        rows = grid(4, 0, "compact")
        for cols in diagonals:
            for a in range(4):
                rows.append([1+(4*i+j)*4+a for i, j in enumerate(cols)])
        count = sum(all(len({sol[i][j] for i, j in enumerate(cols)}) == 4
                        for cols in diagonals) for sol in answers)
        case(64, scramble(64, rows), "anchor", count)
        case(64, scramble(64, rows[:-1]), "anchor", "declined")
    # The 20-row anchor exhausts the labels. The last row may choose
    # any nonempty subset of the four labels still available.
    case(420, scramble(420, subsets(21, 20)), "anchor", factorial(20)*15)

    transfer_path = case(64, scramble(64, grid(4, 2, "compact", [(0, j, -j-1) for j in range(4)])),
             "transfer", 108)
    for q, h, style, want in [(5, 0, "explicit", 161280), (6, 2, "explicit", 28200960),
                               (7, 0, "layers", 61479419904000)]:
        case(q**3, scramble(q**3, grid(q, h, style)), "transfer", want)

    for mode in ["anchor", "transfer"]:
        rows = grid(3, 0, "layers")
        case(27, rows, mode, "declined", work=1)
        case(27, rows, mode, "declined", extra="c p show 1 2 3 0\n")
        case(27, rows, mode, "declined", extra="c p weight 1 3 0\n")
        case(27, rows[:-1], mode, "declined")
        case(27, rows+[[1], [-1]], mode, 0)
    case(12, subsets(4, 3)+[[10]], "anchor", "declined")
    case(27, grid(3, 0, "layers")+[[-1, -13], [-2, -14], [-3, -15]], "transfer", "declined")

    # Two neighboring non-singletons with 17 available slots each
    # exceed the explicit subset branch limit. An isolated row with
    # the same domain is priced in closed form.
    q = 18
    base = subsets(q, q)
    for x in range(1, q+1):
        base.append([-x, -q*q-x])
    base.append(list(range(q*q+1, q*q+q+1)))
    case(q*(q+1), base, "anchor", factorial(q)*(2**17-1))
    base.append(list(range(q*q+q+1, q*q+2*q+1)))
    for x in range(1, q+1):
        base.extend([[-x, -q*q-q-x], [-q*q-x, -q*q-q-x]])
    case(q*(q+2), base, "anchor", "declined")
    case(4097, [[1]], "anchor", "declined")
    case(65, [list(range(1, 66))], "anchor", "declined")

    for _ in range(64):
        rows, total = paired_subsets()
        case(36, scramble(36, rows), "anchor", total)
    for k in range(24):
        rows, total = asymmetric_grid(answers, k)
        rows = scramble(64, rows)
        for mode in ("anchor", "transfer"):
            case(64, rows, mode, total)
    for mode in ("anchor", "transfer"):
        # Inconsistent parity, a tautology, and a repeated unit literal.
        rows = grid(4, 0, "layers")
        case(64, scramble(64, rows+[[1, -5]]), mode, "declined")
        case(64, scramble(64, rows+[[1, -1]]), mode, 576)
        case(64, scramble(64, rows+[[1, 1]]), mode, 144)

    # Differential mutation checks. Verify any successful decoding
    # directly on the original CNF, including units on uncertain rows.
    for k in range(240):
        m, q = rng.choice([(3, 2), (4, 3), (5, 3), (4, 4)])
        rows = subsets(m, q)
        if k % 5 == 0:
            rows.pop(rng.randrange(m, len(rows)))
        elif k % 5 == 1:
            rows.append([rng.choice((-1, 1))*rng.randint(1, m*q)])
        elif k % 5 == 2:
            rows[rng.randrange(m)].pop(rng.randrange(q))
        elif k % 5 == 3:
            j = rng.randrange(m, len(rows))
            rows[j][0] = rng.randrange(1, m*q+1)
        else:
            rows += [rows[rng.randrange(m)][::-1], [1, -1]]
        rows = scramble(m*q, rows)
        case(m*q, rows, "anchor", ("mutations", models(m*q, rows).bit_count()))

    # At the order-nine boundary the two pinned cells have distinct
    # slots but demand the same name. The transfer layout is still
    # verified before the zero price short-circuits decomposition.
    ninth = case(729, scramble(729, grid(9, 3, "layers", [(0, 0, 1), (0, 1, 1)])),
                 "transfer", 0)
    case(1000, grid(10, 0, "layers"), "transfer", "declined")

    # General connected graphs with a planted clique. Clause-level
    # exhaustive counts remain independent of the inferred row graph.
    rng.seed(42407)
    for k in range(600):
        q, m = rng.choice([(2, 7), (3, 5), (3, 6), (4, 4)])
        edges = set(combinations(range(q), 2))
        for j in range(q, m):
            edges.add((rng.randrange(j), j))
            for i in range(j):
                if rng.random() < 0.3:
                    edges.add((i, j))
        covers = [list(range(i*q+1, i*q+q+1)) for i in range(m)]
        rows = [[-a, -b] for i, j in sorted(edges) for a, b in zip(covers[i], covers[j])]
        if k % 3:
            for i in range(1, m):
                covers[i] = rng.sample(covers[i], rng.randint(1, q))
        if k % 4 == 0:
            rows.append([rng.choice([-1, 1])*rng.randint(1, q*q)])
        rows = scramble(m*q, rows+covers)
        case(m*q, rows, "anchor", ("graphs", models(m*q, rows).bit_count()))

    got = batch(jobs)
    assert len(got) == len(jobs), (len(got), len(jobs))
    stats = Counter()
    for (path, _, mode), actual, want in zip(jobs, got, wants):
        if isinstance(want, tuple):
            if actual == "declined":
                stats[want[0] + "_declined"] += 1
                continue
            stats[want[0]] += 1
            want = want[1]
        answer = want if want == "declined" else expected(want)
        assert actual == answer, (mode, path, actual, answer, path.read_text()[:1000])
        stats[mode if actual != "declined" else "declines"] += 1
    assert stats["optional"] >= 100 and stats["mutations"] >= 85, stats
    assert stats["graphs"] >= 500, stats
    for mode, path, want in [("anchor", anchor_path, factorial(10)*50**20), ("transfer", transfer_path, 108)]:
        trace = batch([(path, fuel, mode+"trace")])
        assert len(trace) == 2 and trace[0] == expected(want), trace
        cost = int(re.search(r"work=(\d+)", trace[1]).group(1))
        assert batch([(path, cost, mode+"trace")]) == trace
        assert batch([(path, cost-1, mode)]) == ["declined"]
        print(trace[1])
    trace = batch([(ninth, fuel, "transfertrace")])
    assert len(trace) == 2 and trace[0] == expected(0), trace
    assert "order=9" in trace[1] and "valid=0" in trace[1], trace
    print(trace[1])
    print("Round 9 relations", len(jobs), "cases", dict(stats))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        main(Path(scratch))
