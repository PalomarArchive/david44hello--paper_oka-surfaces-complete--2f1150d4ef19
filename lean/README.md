# Sharp characterization and minimal support of concave lattice barriers

The [single compared theorem](RegistryChallenge.lean) strengthens and sharply characterizes [Lemma 5.3](https://doi.org/10.5281/zenodo.25175913) in any additive abelian group `E` with a translation-invariant metric, a finite move set `M`, and a positive margin `c > 0`. It proves combinatorial sufficiency of midpoint closure and the minimum-neighbor jump condition for finite `P0 ⊆ D` with `r > 0` on `D`, universal inclusion of `midpointClosure M P0` in every finite `HasOpenBarrier` support, finiteness and unique inclusion-minimal strictly concave barrier support (`r ≥ rMin` on `D`, gap at least `2c` on `D`) whenever every move in `M` has infinite order (allowing arbitrary integral relations and ambient torsion), and in nondiscrete metrics exact local equivalence of `HasBarrier` (weak `≥`, open-ball complement) and `HasOpenBarrier` (strict `>`, closed-ball complement) with `P0 ⊆ D`, `r > 0` on `D`, midpoint closure, and the minimum-neighbor jump condition, as well as global equivalence between barrier existence for every finite `P0` (for either barrier variant) and every move in `M` having infinite order.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the mathematical arguments and lists the [18 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes compactness of `K` on a compact elliptic curve, the K3 sewing construction, symplectic estimates, Stein-fibration Oka proofs, and the global Enriques–Kodaira classification.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 19 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
