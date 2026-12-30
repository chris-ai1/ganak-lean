# Ganak in Lean | Round 9

This is a standalone source distribution for Lean 4.38.0-rc2. It was written for Lean 4.10.0 and ported, see "Toolchain" below. It also includes a cumulative patch against Ganak revision c5445a808a0fb8c032d7717c119be317c58983c2. The reference CNFs and the Certify checker come from that revision. The direct counter is experimental. Its soundness has not been proved. A successful count does not constitute a certificate.

## Quick start

Extract this ZIP. With Lean 4.38.0-rc2 and Lake on your path, run the following from the extracted directory.

```sh
cd lean
lake build direct Direct.Precheck
.lake/build/bin/direct ../examples/latin4.cnf 400000000 labeltrace
python3 test_examples9.py
```

The Latin-square command prints `models 576 projections 576 real 576 imag 0` and a trace. Python is optional for running the counter. The separate `lake build` command builds the existing Certify checker.

Run `python3 test_round9.py` from lean/ for the short test suite. It builds the executable, checks all 16 example traces, exercises the configurable commands, checks weighted and projected counts, and sends all 14 structural methods through component localization. The `--extended` option adds the longer generated, exhaustive and fixture tests for this round.

### Integrity check

Before building or modifying the extracted files, run `sha256sum -c SHA256SUMS` from the directory containing this README on systems with GNU coreutils. The manifest covers every other file in the ZIP.

## Toolchain

The sources in lean/ build with the toolchain named in lean/lean-toolchain, Lean 4.38.0-rc2. The port from Lean 4.10.0 changed names and argument conventions of library lemmas and functions, and the following.

- The direct counter uses `Std.HashMap` in place of `Lean.HashMap`. The order in which a table is traversed can differ, so traces and work counters can differ from those in results.txt, which were recorded with Lean 4.10.0. Counts do not depend on it.
- The soundness theorems of Certify now depend on `Classical.choice` as well as `propext` and `Quot.sound`. In this toolchain, definitions of the core library that the checker uses, such as `Nat.land`, need it. Certify/Test.lean expects the three axioms.
- Two functions of the checker have the constant first in a product: `ones` in Certify/Domains.lean and `slot` in Certify/Bdd.lean. The values are the same. Otherwise the kernel runs out of stack when it unfolds them.
- `direct.patch` and `round9.patch` still hold the Lean 4.10.0 sources.

## Installation

The standalone tree is ready to build. For an existing checkout, apply one of the following patches from its root.

- `round9.patch` updates the round 8 distribution.
- `direct.patch` adds the full Lean counter and tests to the C++ revision above.

Both patches affect only the lean directory. The reference fixtures, C++ validation driver, results and documentation are included separately in this ZIP.

## Round 9

This archive contains the complete Lean source, the existing Certify checker, regression programs, reference CNFs, examples, validation files and two alternative patches. No earlier ZIP or Ganak checkout is needed to build the Lean programs. The archive excludes the upstream C++ solver tree, generated Lake objects, toolchain and native executables.

### Search and restarts

The new **dispatch** mode can send a residual component to a structural counter after a split or a decision. The hook runs on a cache miss. It gives each candidate a local variable numbering and exact literal prices, leaving global scale, free variables and the outer denominator to the caller. A decline continues with the original trail. A successful call stores a count in the search cache. Diagram construction bypasses the hook because it needs a node for the component. Use **dispatchtrace** to inspect attempts, acceptances, methods and work allocated.

The new **harvest** mode keeps a bounded archive of counted visible cubes. At restart boundaries, failed-literal tests remove implied pins and complementary siblings can merge. A verified symmetry or a variable free under the remaining pins can supply another cube. The solver checks each candidate against completed regions and subtracts it from the pending frontier by splitting on the first mismatching literal. An unsuccessful transformation leaves the old frontier and counts intact. **harvesttrace** reports merges, probes, images, overlaps and new fragments.

### Structural counters

The modes below also work in batch runs and as methods for component dispatch. Direct calls can return `declined` on an unsupported structure or a budget limit. Use `auto` for fallback. The automatic portfolio retains its earlier whole-input methods first. After composition and ordinary shared search, it can also try dispatch, SAT-prefix conditioning and harvest.

| Mode | Trace | Method |
|---|---|---|
| labels | labeltrace | Discover a cell partition, enumerate complete placements for each label and join disjoint masks. Signed complex literal prices are supported on fully shown inputs. |
| anchor | anchortrace | Recover signed label matrices, propagate pinned cells and combine residual component polynomials. |
| transfer | transfertrace | Count compatible permutations across a verified product of cliques. |
| words | wordtrace | Recover compact or expanded ordered-word networks. Count equivalent operand multisets and evaluate deterministic word programs. |
| separator | septrace | Condition on a small cut, solve residual components and merge hidden witness alternatives. |
| quadratic | quadtrace | Evaluate Boolean quadratic systems using character sums, with an affine intersection route for structured bilinear systems. |
| distance | distancetrace | Recover Hamming centers and threshold networks. Evaluate packed candidates and count projected residuals. |
| requests | requesttrace | Group recurring conditional clauses, recycle expired bits and keep incompatible hidden witnesses separate. |
| selectors | selectortrace | Count nonempty subsets of enabled selectors, including hidden selectors and priced visible choices. |
| moments | momenttrace | Group equivalent selector rows and apply inclusion-exclusion with binomial multiplicities. |
| hulls | hulltrace | Track required points in a Boolean subcube and exclude forbidden points. |
| common | commontrace | Intersect SAT witnesses, jointly refute the remaining backbone candidates and count with the established units. |
| cofactors | cofactortrace | Refine signed literal colors and reuse exact renamed SAT-prefix residuals. |
| determined | determinedtrace | Find hidden variables fixed by the shown assignment using two SAT copies. Give newly shown coordinates neutral prices before counting. |

### Trying the new modes

Run from the lean directory after building as described below. The command with `--components` selects which methods may handle residual components. The final two numerical arguments to `--harvest` set the first trigger interval and the restart bound.

```sh
D=.lake/build/bin/direct
"$D" ../tests/cnf-files/bjdefer.cnf 200000000 dispatchtrace
"$D" --components ../tests/cnf-files/arjun_keep_projection.cnf 200000000 tables bdd
"$D" --harvest ../tests/cnf-files/bjdefer.cnf 200000000 decisions 4 16
```

To inspect every new method on a small example, run `python3 test_examples9.py` from lean/. The input headers under examples/ include expected answers. For instance, these commands exercise a weighted projected distance count and two ways of counting the same Latin square.

```sh
"$D" --cofactors ../examples/signed-cofactors.cnf 200000000 1
"$D" ../examples/priced-ball.cnf 400000000 distancetrace
"$D" ../examples/latin4.cnf 400000000 labeltrace
"$D" ../examples/latin4.cnf 400000000 transfertrace
```

The final argument to `--cofactors` selects variable 1 as the indicator. The two residuals have opposite polarities and different free-variable factors. One signed cache hit gives a total of 120 models. The distance example has 18 full assignments and 11 visible assignments with complex weight `197/81 - 451/81 i`. Both Latin counters return 576. The trace shows which structure each method recovered.

For major resource limits and partial implementations see Coverage.md. Test outcomes for this build are in results.txt. Trace lines describe the computation and carry no formal guarantee.

## Round 8 features

Three new strict counting modes are available in the standalone executable, in batch jobs and as fallbacks in the automatic portfolio. They use the existing Lean toolchain and exact arithmetic. The previous compiler flags are unchanged.

| Mode | Trace mode | Scope |
|---|---|---|
| add | addtrace | Reduced ordered algebraic decision diagrams. Hidden variables are summed out before visible variables. Terminal values store full counts, projection counts and complex mass. |
| joins | jointrace | Dense elimination on unweighted, fully visible CNFs. Equal table contents share an ID. A join can be reused after renaming when every local coordinate, dimension and input ID agrees. |
| domain | domaintrace | Finite-domain propagation followed by mixed-radix sum/product elimination. Each separator carries a table of counts for the remaining labels. Tree components pass unary messages. |

The domain solver restricts an interchangeable clique to increasing labels and restores its factorial multiplicity. It requires equal lists, identical closed neighborhoods and a common palette with only disequality edges. Propagation removes a label only when a neighbor offers no compatible value. The solver preserves the free-variable factor and charges generated helper domains separately.

SAT-prefix conditioning can now contract the remaining formula with these backends. On each uncached residual, prefix tries dense joins, algebraic diagrams and shared search within one allowance. A failed contraction leaves the original residual available for the next method. The counters dense, diagrams and searches record successful uncached calls. Use prefixjoins, prefixadd or prefixshared to select a single residual engine. Earlier probes can still retry at a deeper prefix.

Run these examples from lean/ after building.

```sh
D=.lake/build/bin/direct
"$D" ../examples/repeated.cnf 200000000 jointrace
"$D" ../examples/clique.cnf 200000000 domaintrace
"$D" ../examples/long.cnf 200000000 addtrace
"$D" --prefix ../examples/indicators.cnf 200000000 1
```

The independent pairs give 3^50 models. The five-vertex clique has 120 colorings. A single 120-variable clause excludes one complete assignment and admits all four projections onto its first two coordinates. The last example counts 120 models using two prefixes that share a residual table.

## Round 7 features

| Modes | What they count |
|---|---|
| symmetry, symtrace | Signed comparison cliques with clause-preserving reflections and adjacent swaps. The search restores each representative's multiplicity, including ties. |
| colors, colortrace | List colorings with up to 64 colors. The solver aligns independently permuted palettes along edges and checks consistency around cycles. It branches once per class of interchangeable colors. |
| restartcubes, restarttrace | Disjoint visible cubes with a decision-based Luby clock. The trace separates cube restarts from inner search restarts. |
| conflictcubes, componentcubes | The same frontier with conflicts or component cache lookups driving the clock. |
| prefix, prefixtrace | A SAT witness selects a prefix. A separate trail conditions the original formula. Only fully counted prefixes are blocked. The solver reuses residual counts across variable renamings. |

The symmetry, colors and prefix routes require unweighted inputs with all variables visible. The dynamic cube routes support projections and exact complex prices. The earlier cubes mode and dynamic trail schedule remain available independently. Automatic dispatch tries signed symmetry before comparison and uses color reduction inside finite. It also reserves fallback work for prefix and restartcubes after shared search declines.

After building, run these examples from the lean directory. The first example counts 1,066 assignments using 75 representatives.

```sh
D=.lake/build/bin/direct
"$D" ../examples/comparison-grid.cnf 200000000 symtrace
"$D" ../examples/colors.cnf 200000000 colortrace
"$D" ../examples/indicators.cnf 200000000 prefixtrace
"$D" --prefix ../examples/indicators.cnf 200000000 1
"$D" --restart-cubes ../examples/chain.cnf 200000000 decisions 1 128
```

The optional prefix IDs select a set of indicators. The solver ranks them by activity. With no IDs it selects up to 32 automatically. The restart command accepts decisions, conflicts or components followed by the initial Luby interval and the maximum number of restarts. Defaults are 8 and 128. Both commands print the answer followed by statistics. A decline discards all partial counts.

## Earlier structural routes

`auto` tries specialized algorithms within a shared allowance before component composition and general search. Use `autotrace` to see which route succeeded. Each route returns an exact candidate or declines. Structural methods have work, width and storage limits. The bound is an internal estimate. Performance on a given instance can change in either direction.

| Modes | Purpose |
|---|---|
| circuit, affine, control, condition | Signed gates and truth tables, affine constraints, guarded comparisons and common-guard subtraction |
| finite, placement, relations, comparison | Finite-domain solving, exact covers, signed set labels and complementary clauses |
| hamming, threshold, project | Projection ranges, residual sharing and enumeration with hidden multiplicities |
| tables, residual, sweep, coverage | Dense tables, conditional elimination, assignment frontiers and crossing-clause masks |
| bdd, bddfront, bddtrace | Ordered decision diagrams, alternate variable order and cut statistics |
| cubes, cubetrace | Disjoint projected cubes on a resident solver, with optional statistics |
| eliminate, compose | Extended elimination or component composition with shared-search fallback |

Strict structural modes can decline even when the general solver can count the instance. The exact bounds, method differences and outstanding C++ features are summarized in Coverage.md. The new exact arithmetic commands are described below.

## Earlier search improvements

- After first-UIP analysis, Jump and Trail use surviving binary implications to remove redundant literals. The asserting literal stays first. The solver recomputes the jump level and literal block distance after shortening. Use binary=0 or binary=1 with --solve to compare. The default is enabled. The binaryTried and binaryRemoved counters report analyzed clauses and removed literals.
- Incremental solving retains the assumption suffix at each decision level. After backjumping, it replays the suffix from the landing level. A root restart rechecks the necessary assumptions. The skippedPins counter reports avoided checks.
- Advanced preprocessing temporarily excludes a clause while trying its negated literals. A conflict can justify deleting the original clause. Implied false literals can be dropped. Sequential updates prevent two duplicate clauses from justifying each other's deletion.
- Direct/Elimination.lean restores dense bucket elimination from src/direct_count/elimination/count.cpp. It groups clauses by scope, multiplies and sums their tables, and drops equal slices. It extends the unweighted method to exact complex prices and projections by eliminating hidden variables before visible variables. An empty bucket still counts its free variable.

Strict tables mode declines initial clauses over eight variables, joins with more than eight remaining neighbors, or exhausted resource limits. The eliminate preset reserves two thirds of the budget for shared search when the table pass declines. The residual route uses unique OR gates and residual branching. The upstream join cache remains open. No benchmark improvement is assumed from the new dispatcher.

## Build and count

Run these commands from the extracted directory with Lean 4.38.0-rc2 and Lake on PATH. The solver has no package dependencies outside that toolchain.

```sh
cd lean
lake build direct Direct.Precheck
D=.lake/build/bin/direct
F=../tests/cnf-files/bjdefer.cnf
"$D" "$F" 200000000 defertrace
"$D" --solve "$F" restart=luby first=8 defer=1 reduce=16 target=32 stats=1
"$D" ../tests/cnf-files/wpmc_rational.cnf
"$D" --help
```

The first invocation reports 2,472 assignments. The last CNF has projected weight 11/30. The columns give full assignments, distinct projected assignments and the real and imaginary parts of the exact weighted sum. A zero weighted sum can coexist with satisfying assignments. The parser accepts DIMACS with Ganak show and weight comments. A single-file invocation that prints `declined` has no answer. Work limits are internal estimates and do not enforce a wall-clock limit. The current Lake configuration favors quick builds with -O0 for the Direct library.

For an existing checkout at the base revision, apply `direct.patch` from the repository root with `git apply`. The patch covers the Lean directory. Keep the validation directory next to lean for the optional C++ test. The archive already contains patched sources.

## Where to look

- **Conflict handling** — Learn builds an implication graph, resolves to the first unique implication point and minimizes the clause. Jump propagates watched literals and asserts the learned clause at its target level. Trail, Schedule, Forget and Distill implement restart policies, reason protection, database reduction and bounded clause shortening.
- **Counting across jumps** — Shared counts independent components with an indexed residual formula and bounded cache. When a jump lands at the same decision level during the second branch, defertrace can keep the completed sibling and skip a now-impossible branch. Deeper jumps invalidate affected partial totals. Compare trace, defertrace, tunedtrace and reducetrace.
- **Preprocessing** — Preprocess covers implication components, self-subsuming resolution, probing and vivification. Advanced, Backbone, Compact, Inline, Unique and Reduce extend simplification. Cut and Remainder compose partial answers. Blocked deletes clauses on hidden pivots, then subtracts the excess full assignments in reverse order. See lean/Preprocessing.md.
- **Parity** — Affine recognizes complete parity families up to width 16 and uses binary Gaussian elimination. Inclusion-exclusion handles at most 12 additional visible clauses. The projected count divides out the hidden null space. Strict affine mode declines unsupported instances. Portfolio.lean defines the automatic ordering and fallback budgets. The search preset is an alias of shared.
- **Incremental solving** — Assumptions can constrain hidden variables. Each query reuses the learned database and eligible component entries. The core command minimizes failed assumptions by deletion. Union and outside partition overlapping cubes of visible variables.

```sh
printf 'count\ncount 1\ncore 1 -1\nunion 1 | -2\noutside 1 | -2\nstats\nreset\n' | "$D" --incremental "$F"
```

## Extra arithmetic commands

Run `"$D" --poly file.cnf 2` for two polynomial variables named x0 and x1. Use `"$D" --laurent file.cnf 2` for z0 and z1 with signed powers. Both accept up to 32 variables. Use explicit products such as `c p weight 1 1/2*z0^(-2)*z1-3 0`. A missing opposite literal receives the complementary weight. A compiled diagram is evaluated with sparse rational coefficients. Large products or tables can decline. Terms are sorted for reproducibility.

For integer prices, `"$D" --mod file.cnf 2` returns the parity of the exact sum. Other moduli of at least two are accepted. This performs integer reduction after counting. These commands print the distinct projection count separately from the value. Hidden witnesses never contribute extra prices.

## Diagrams and queries

```sh
P=../tests/cnf-files/wpmc_rational.cnf
"$D" --compile-trail "$P" example.bdnnf
"$D" --read-weighted example.bdnnf "$P" count
"$D" --read example.bdnnf full 0
"$D" --query-trail "$P" lits
```

Use a new output filename. The exporter refuses an existing path. Stored queries support the canonical uncompressed BDNNF v2 subset produced here, with size and structural checks. The price file supplies weights on a matching universe and projection. The reader does not establish equivalence to the original CNF. A diagram keeps one witness per distinct projection. Use the incremental solver to ask about hidden assumptions. Query commands include count, model or full with a zero-based rank, lits, core for forced literals, and sat for batches separated by a vertical bar.

## Reproduce checks

Run from lean/. The C++ test needs a C++17 compiler named g++ and GMP development headers. Its driver uses the upstream structural scanner and clean-node check. Python tests use the standard library.

```sh
python3 test_upstream.py
python3 test_upstream.py restartcubes conflictcubes componentcubes dispatch harvest
python3 test_routes9.py
python3 test_search9.py
python3 test_examples9.py
python3 test_edges9.py --count 300
python3 test_binary9.py
lake env lean --run TestCofactors.lean 512
lake env lean --run TestLocalized.lean
python3 test_cross9.py --count 512
python3 test_determined9.py
python3 test_labels9.py
python3 test_words9.py
python3 test_relations9.py
python3 test_circuit9.py
python3 test_hulls9.py
python3 test_coverage9.py
lake env lean --run TestComponents.lean 1024
lake env lean --run TestLedger.lean 256
for t in Anchor Transfer Separator Distance Quadratic QuadraticRank Words; do
  lake env lean --run "Test$t.lean"
done
python3 test_round8.py
python3 test_routes8.py
python3 test_round7.py
python3 test_partitions7.py
lake env lean --run TestDynamic.lean 3000
lake env lean --run TestSymmetry.lean 512
lake env lean --run TestPrefix.lean 1600
python3 test_routes6.py
python3 test_structural6.py
python3 test_relations6.py
python3 test_condition6.py
python3 test_fields6.py
for t in Placement Project Sweep Residual Circuit Finite; do
  lake env lean --run "Test${t}.lean" 1000 || exit 1
done
python3 test_affine.py
python3 test_tables.py
python3 test_binary_switch.py
lake env lean --run TestBinary.lean 4096
lake env lean --run TestAsymmetric.lean 512
lake env lean --run TestJumpReplay.lean
python3 test_blocked.py
python3 test_runs.py
python3 test_cpp.py
python3 stress_shared.py --batch 32
python3 TestStructured.py --count 256
python3 TestRepeated.py --modes remainder
lake env lean --run TestTrail.lean
lake env lean --run TestForget.lean
lake env lean --run TestRestart.lean
lake env lean --run TestIncremental.lean
lake env lean --run TestProbe.lean 1024
```

Large inputs with repeated adjacent clauses use a line-oriented parsing shortcut. It checks the original clause count before collapsing runs and delegates split or multi-clause lines to the standard parser. The original Certify checker is unchanged.

The optional `python3 test_label_limits9.py --size 64` run checks a dense board with 129,024 binary exclusions. It can take substantially longer than the small examples.

The upstream test checks expected exact weights from the fixture comments. The randomized oracles also compare full and projected counts, including signed complex prices. See results.txt for round 9. The files results-r8.txt, results-r7.txt, results-r6.txt, results-r5.txt and results-r4.txt describe earlier builds. Ganak-r4-validation.md records observations before workspace loss and should not be used as evidence for this build.

## Comparing the two rounds

For an optional recognition comparison, run `python3 compare_round9.py /path/to/round8/lean/.lake/build/bin/direct` from lean/ with the earlier executable available. This gives each of the 20 earlier and 34 current structural methods the same budget per input. The comparison separates the 34 upstream fixtures from the 11 new example files and checks every accepted answer. Results depend on the chosen work limit. Both rounds also have general-purpose methods outside this comparison.

## Baseline and limits

Round 9 starts from the saved round 8 archive. It inherits the earlier recovery of round 4. Some earlier specialized routines, including the original signed transversal shortcut, have not been restored byte for byte. Transversal.lean currently defines the shared answer type. Formal soundness proofs are deferred. See Coverage.md for the remaining implementation gaps.
