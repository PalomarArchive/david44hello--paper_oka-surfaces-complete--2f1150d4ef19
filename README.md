# Sharp characterization and minimal support of concave lattice barriers

In an additive abelian group `E` with a translation-invariant metric, when can every finite forbidden set `P0` be enlarged to a finite weighted barrier `(D, r)` so that, for all sufficiently small `ε > 0`, every point outside the open `ε r(q)`-balls around `D` has a strict-margin escape `x + e` or `x - e` clearing every `q ∈ D` by `ε (r(q) + c)` for every move `e` in a finite move set `M`? Lean proves a sharp characterization strengthening [Lemma 5.3](https://doi.org/10.5281/zenodo.25175913).

For any finite move set `M` and strict margin `c > 0`:

| Setting | Verified result |
|---|---|
| Any invariant-metric abelian group | For finite `P0 ⊆ D` and `r > 0` on `D`, midpoint closure of `D` and the minimum-neighbor jump `min (r (q + e)) (r (q - e)) + c ≤ r q` imply the weak-inequality (`≥`, open-ball complement) barrier `HasBarrier M c P0 D r`. |
| Any invariant-metric abelian group | Every finite support `D` satisfying even the weakened strict-inequality (`>`, closed-ball complement) barrier `HasOpenBarrier M c P0 D r` contains `midpointClosure M P0`. |
| Every `e ∈ M` has infinite order | Allowing arbitrary integral relations among `M` and arbitrary torsion in `E`, `midpointClosure M P0` is finite and itself supports a strictly concave `HasBarrier` with arbitrary positive floor `rMin > 0` and arithmetic-mean concavity gap at least `2c` (recovering Lemma 5.3 at `M = {u, v}`, `c = 1/2`, `rMin = 2`). |
| Nondiscrete invariant-metric abelian group | For finite `P0`, `D` and `r : E → ℝ`, `HasBarrier` and `HasOpenBarrier` are both equivalent to `P0 ⊆ D`, `r > 0` on `D`, midpoint closure of `D`, and the minimum-neighbor jump condition; universal barrier existence over all finite `P0` holds if and only if every move in `M` has infinite order. |

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The sole comparison covers `ConcaveBarrier.strict_margin_barrier_classification`. Compactness of `K` on a compact elliptic curve, the complex-geometric K3 sewing construction, symplectic estimates, Stein-fibration Oka proofs, and the global Enriques–Kodaira surface classification remain outside it. The [supporting library](lean/CLAIM_MAP.tsv) contains 18 separate declarations (10 unconditional pure-Mathlib components, 4 abstract non-vacuity consistency witnesses, and 4 conditional headline reductions).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
