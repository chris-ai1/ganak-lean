# Ganak Lean port | Validation notes, 29 December 2026

These results refer to the implementation tested before the executor disconnected. They do not certify the reconstructed files. Soundness proofs were deferred.

- All 31 tested counting presets matched the expected weights of 34 upstream fixtures, including bjdefer.cnf. The 70-variable fixture has 2,472 models. On one shared-trail build, preserving the completed side cut decisions from 590 to 461. Aggressive deletion increased them to 712.
- A 56-input synthetic study used two orderings of grids, cycles, pigeonholes and strips, with a 15-second cutoff per case per mode under concurrent load. Guided solved 35, search 50, compact 50, adaptive 50 and hybrid 51. Hybrid solved 17 cases missed by guided and timed out on one that guided solved. These are synthetic inputs, separate from the earlier round-two data.
- The blocked-clause test checked all 4,096 subsets of the signed proper binary clauses over three variables under all eight projection choices. Full multiplicity changed in 7,844 cases and reverse corrections recovered the expected totals.
- Incremental tests covered 71,680 weighted assumption and failed-core pairs. The restart guard passed 288 paired checks and 11,800 instrumented trail closes. Active reasons remained protected during learned database reduction.
- Independent Python and Ganak C++ structural checks agreed on 10,000 variables and 15,001 nodes in a two-frame BDNNF. The projected witness test checked 1, 27, 42 and 309 projected models against the original 2,472 assignments.
- One early compaction bug overcounted seed 8000001 as 5,120 models. The corrected formula has 5 models, 2 projections and exact mass 10/9 minus 20/27 i. Seed 9914829 exposed a restart and deletion cycle. With a retention reserve and restart cap, the correct 10 models and 10 projections took 71 decisions and 46,729 work units.
- The final clean build after replacing large list conversions was interrupted. Earlier builds passed the regression suites. Formal soundness and full C++ parity remain open.
