# Seven squares on thirteen points with no repeated vertex pair

A Lean 4 proof candidate for Sascha Kurz’s 13-point conjecture. The formalization establishes an exact maximum of **seven** and is available for independent review. This project makes no claim of priority or peer review.

## Statement

Take any set of 13 distinct points in the Euclidean plane. Count **every** four-element subset forming the vertices of a square, of any direction and positive side length. Assume no two distinct squares share two vertices. The largest attainable count is 7.

The question is [Conjecture 53, p. 33 of arXiv:2112.12716v2](https://arxiv.org/pdf/2112.12716v2#page=33), previously [Conjecture 43, p. 17 of v1](https://arxiv.org/pdf/2112.12716v1#page=17). In [Appendix D, p. 53](https://arxiv.org/pdf/2112.12716v2#page=53), Table 7 gives the interval 7–8. The rightmost diagram below it supplies the example attaining 7.

Start with [Proof.lean](Proof.lean). The type of `Kurz.exact_statement` spells out the coordinates, the metric equations for a square, the biconditional defining the full family and the condition on vertex pairs. A greatest element statement gives both the upper bound and its attainment.

## Reproduce

Install Git and [elan](https://github.com/leanprover/elan). From the project root run

    lake env lean --version
    lake exe cache get
    lake build
    lake env lean Proof.lean
    lake env lean Squares.lean
    lake env lean --run Replay.lean Proof

The initial setup fetches dependencies. The cache command is optional. The project pins Lean 4.24.0 and [mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), including a Lake dependency manifest. For a memory-constrained machine, try `export LEAN_NUM_THREADS=2` before the build.

Selected checks should print

    Kurz.solution : Conjecture53
    Kurz.metric_solution : IsGreatest MetricCounts 7
    'Kurz.exact_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
    (13, 7, true)

The example output records point count, square count and admissibility. The proof of that example uses `decide +kernel`. The display from `#eval` serves only as a quick check.

## How the proof works

1. Choose any eight squares in a putative counterexample. Delete low-incidence points and extract five pairwise meeting squares whose union has at most eleven points. This part uses incidence counting and elementary graphs.
2. Label the resulting configuration. There are two possible patterns, with ten and eleven vertices. A direct similarity normalizes two chosen vertices. Each ordered square admits six completions, including both side and diagonal choices, so each pattern requires $6^5=7776$ choices.
3. Eliminate the unknown complex coordinates using exact Gaussian-integer coefficients. The checks include the singular equations. The ten-point pattern forces inconsistency or a repeated vertex. The eleven-point pattern reduces to four specified sets after excluding a configuration with a repeated vertex pair.
4. If eight squares existed, the two remaining points could be added in order, each completing a square with three old vertices. Formal completeness of that construction reduces the extension check to two finite steps. The initial coordinates are arbitrary real numbers.

No bound for twelve points is assumed in `Kurz.solution`. The historical conditional statement in [Kurz13.lean](Kurz13.lean) is instantiated with the new proofs in [Proof.lean](Proof.lean).

## Source guide

| Step | Declarations and files |
| --- | --- |
| Metric equivalence and lower bound | `mem_squares_real` and `verified_example` in [Squares.lean](Squares.lean) |
| Deletion and small cases | `core_of_eight` and `extract_le_seven` in [Kurz13.lean](Kurz13.lean) |
| Eight-square extraction | `extraction8` in [Extraction.lean](Extraction.lean), using [Cover.lean](Cover.lean), [HighCover.lean](HighCover.lean) and [PathFive.lean](PathFive.lean) |
| Incidence patterns and normalization | `shapes_of_five` in [Shapes.lean](Shapes.lean), `normalize` and `six` in [Normalize.lean](Normalize.lean) |
| Exact finite certificates | `no_plain` in [Plain.lean](Plain.lean), `classify_eleven` in [Triple.lean](Triple.lean) |
| Classification and extensions | `classification` in [ShapeBridge.lean](ShapeBridge.lean), `new_corner_integral` in [Extensions.lean](Extensions.lean), `upperSeven_of_seed` in [Kurz13.lean](Kurz13.lean) |
| Exact maximum | `metric_iff` in [MetricAudit.lean](MetricAudit.lean), `solution` and `exact_statement` in [Proof.lean](Proof.lean) |

## Verification boundary

The proof uses Lean’s kernel for finite certificates. It has no custom axioms, placeholders, `native_decide` calls or external search results as premises. The separate [Replay.lean](Replay.lean) program reads the compiled local declarations, rejects local axioms, placeholders, unsafe and partial declarations, and sends them through the same Lean kernel again against the external dependencies. The audited run checked 521 declarations including 409 theorems in 18 project modules. The Lean toolchain and imported external modules remain trusted. Readers should compare the expanded statement and the transcribed example with Kurz’s original text.

## Contribution disclosure and status

OpenAI GPT models working through Codex helped select the problem, derive the mathematical argument, explore cases, implement the Lean proofs and replay program, run the checks and draft the documentation. Exploratory Python outputs are not inputs to the proof. Human authorship, eligibility, contributions, affiliations, responsibility for submission, the submission venue and licensing decisions are pending review. No licence has been selected for this repository.

## Reference

Sascha Kurz, *Plane point sets with many squares or isosceles right triangles*, [arXiv:2112.12716v2](https://arxiv.org/abs/2112.12716v2), 7 December 2026. The [first version](https://arxiv.org/abs/2112.12716v1) is dated 23 December 2021.
