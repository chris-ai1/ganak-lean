# Counting with preprocessing

These modules are executable translations and adaptations of Ganak simplification and decomposition ideas. The source was reconstructed after the workspace interruption. Formal verification is deferred. Bounded passes can decline and the command-line portfolio may then try another exact method.

## How to run

From the Lean package, use Lean 4.38.0-rc2 and run

```sh
lake build direct Direct.Precheck
.lake/build/bin/direct --solve example.cnf compact=1 backbone=1 stats=1
.lake/build/bin/direct example.cnf 20000000000 hybrid
python3 TestStructured.py --count 256
```

The solver returns full model count, projected model count and the real and imaginary parts of the weighted projected count. Configuration flags are described by `direct --help`. A reported decline means no complete answer was obtained with that configuration and budget. A zero weighted count alone does not establish unsatisfiability.

## Passes and invariants

* `Advanced` adds short resolvents and hyper-binary implications. Sequential transitive reduction excludes previously removed edges. Longer clauses can lose a literal that implies another literal in the clause.
* `Backbone` finds a model with a bounded SAT search. A second model eliminates differing coordinates from consideration. A literal becomes a unit only after the opposite assumption is refuted. Incomplete searches yield no inference.
* `Reduce` propagates units and failed binary pairs using signed occurrence lists and tracks the last remaining literal by XOR. Input rows must first be normalized.
* `Compact` folds signed equivalences and units, removes total definitions, and densifies the residual variable space. `Unique` uses truth tables over at most ten neighbours for partial definitions and detects aliases, forced values and locally independent pivots. A visible pivot with different prices cannot be dropped as an ordinary definition. Projection must also distinguish the feasible extensions.
* `Inline` expands signed two-input OR gates with one additional use. Gate rows cannot simultaneously serve as a selected use. Shared uses are expanded together.
* `Cut` isolates a separating disjunction and counts feasible witnesses of each local trigger. A visible assignment can have both satisfying and falsifying hidden extensions. The excluded images on a side are the complete local image minus the image with a satisfying trigger witness.
* `Remainder` multiplies solved components and free-variable factors, then passes every unresolved component intact to a fallback solver. Dense local inputs use integer prices. Original scale and denominator are applied once.

The `hybrid` route attempts contraction before component processing. Planning budgets are deterministic work estimates. They do not measure memory use or exact machine time.

## Regression tests

```sh
lake build Direct.Precheck
for name in Advanced Backbone Reduce Compact Unique Inline Cut Remainder Budgets; do
  lake env lean --run "Test${name}.lean" || exit 1
done
lake env lean --run TestUnique.lean 0 256
lake env lean --run TestReduce.lean 512 20000
python3 TestStructured.py --count 2048 --first-seed 1 --modes hybrid compact cut remainder blocked
```

The Lean tests use exhaustive assignments on small inputs. `TestUnique` covers all three-variable relations, eight projection masks and three price patterns in its long mode. The Python oracle evaluates clauses as integer bitsets, collapses hidden images, and accumulates exact Gaussian rational prices. It periodically cross-checks its bitsets against scalar evaluation. Each failing case is identified by its seed.

