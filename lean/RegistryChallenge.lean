-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.MetricSpace.Basic

/-! # Sharp characterization and minimal support of concave lattice barriers

This standalone formalization strengthens and characterizes Lemma 5.3
(the concave lattice barrier with strict margin) of *The Oka Property Is
Completely Classified for Compact Complex Surfaces*.

In any additive abelian group `E` with a translation-invariant metric, a finite
move set `M`, and a positive margin `c > 0`, the theorem establishes:
1. Combinatorial sufficiency: for finite `P0 ⊆ D` and `r > 0` on `D`, midpoint
   closure of `D` together with the minimum-neighbor jump condition
   `min (r (q + e)) (r (q - e)) + c ≤ r q` implies `HasBarrier M c P0 D r`.
2. Universal necessity of `midpointClosure M P0` inside every finite barrier
   support `D` satisfying even the weakened strict-inequality (`>`, closed-ball
   complement) barrier condition `HasOpenBarrier M c P0 D r`.
3. Whenever every move in `M` has infinite order (allowing arbitrary integral
   relations among `M` and arbitrary torsion in `E`), `midpointClosure M P0` is
   finite and itself carries a strictly concave radius profile with arbitrary
   positive floor `rMin > 0`, realizing `HasBarrier M c P0 D r` on the unique
   inclusion-minimal support.
4. When the metric is nondiscrete, for any finite `P0`, `D` and `r : E → ℝ`,
   both the weak-inequality (`≥`, open-ball complement) barrier `HasBarrier`
   and the strict-inequality (`>`, closed-ball complement) barrier
   `HasOpenBarrier` are equivalent to `P0 ⊆ D`, `r > 0` on `D`, midpoint
   closure of `D`, and the minimum-neighbor jump condition; and universal
   barrier existence over all finite `P0` holds if and only if every move in
   `M` has infinite order.

The complex-geometric K3 sewing construction, compactness of `K` on a compact
elliptic curve, and global Oka surface classification remain outside this
comparison.
-/

@[expose] public section

namespace ConcaveBarrier

universe u

/-- A set `S ⊆ E` is midpoint-closed under a finite move set `M` if `q ∈ S`
whenever `q + e ∈ S` and `q - e ∈ S` for some `e ∈ M`. -/
def IsMidpointClosed {E : Type u} [AddCommGroup E] (M : Finset E) (S : Set E) : Prop :=
  ∀ q : E, ∀ e ∈ M, q + e ∈ S → q - e ∈ S → q ∈ S

/-- The midpoint closure of `P0` under `M`: the intersection of all subsets of
`E` containing `P0` that are midpoint-closed under `M`. -/
def midpointClosure {E : Type u} [AddCommGroup E] (M P0 : Finset E) : Set E :=
  ⋂ (S : Set E) (_ : (P0 : Set E) ⊆ S) (_ : IsMidpointClosed M S), S

/-- `D` with radius profile `r` is a weak-inequality (`≥`, open-ball
complement) strict-margin barrier for marked set `P0`, move set `M`, and
margin `c` if `P0 ⊆ D`, `r > 0` on `D`, and for all sufficiently small `ε > 0`,
every `x ∈ E` outside the open `ε r(q)`-balls around `D` has, for each `e ∈ M`,
a translate `x + e` or `x - e` at distance at least `ε (r(q) + c)` from every
`q ∈ D`. -/
def HasBarrier {E : Type u} [AddCommGroup E] [MetricSpace E]
    (M : Finset E) (c : ℝ) (P0 D : Finset E) (r : E → ℝ) : Prop :=
  P0 ⊆ D ∧
  (∀ q ∈ D, 0 < r q) ∧
  ∃ ε0 : ℝ, 0 < ε0 ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∀ x : E,
      (∀ q ∈ D, ε * r q ≤ dist x q) →
      ∀ e ∈ M,
        (∀ q ∈ D, ε * (r q + c) ≤ dist (x + e) q) ∨
        (∀ q ∈ D, ε * (r q + c) ≤ dist (x - e) q)

/-- Weakened strict-inequality (`>`, closed-ball complement) strict-margin
barrier quantified only over points strictly outside the closed `ε r(q)`-balls
around `D`. -/
def HasOpenBarrier {E : Type u} [AddCommGroup E] [MetricSpace E]
    (M : Finset E) (c : ℝ) (P0 D : Finset E) (r : E → ℝ) : Prop :=
  P0 ⊆ D ∧
  (∀ q ∈ D, 0 < r q) ∧
  ∃ ε0 : ℝ, 0 < ε0 ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∀ x : E,
      (∀ q ∈ D, ε * r q < dist x q) →
      ∀ e ∈ M,
        (∀ q ∈ D, ε * (r q + c) ≤ dist (x + e) q) ∨
        (∀ q ∈ D, ε * (r q + c) ≤ dist (x - e) q)

/-- Sharp characterization and unique minimal support of strict-margin concave
lattice barriers in additive abelian groups with a translation-invariant metric.

For any finite move set `M` and strict margin `c > 0`:
(1) for finite `P0 ⊆ D` and `r > 0` on `D`, midpoint closure of `D` and the
minimum-neighbor jump `min (r (q + e)) (r (q - e)) + c ≤ r q` are sufficient
for `HasBarrier M c P0 D r`;
(2) every finite `HasOpenBarrier M c P0 D r` support `D` contains
`midpointClosure M P0`;
(3) if every `e ∈ M` has infinite order, then for every finite `P0` and positive
floor `rMin > 0`, `midpointClosure M P0` is finite and itself supports a
strictly concave `HasBarrier M c P0 D r` with `r ≥ rMin` on `D` and concavity
gap at least `2c` on `D`;
(4) if the metric is nondiscrete, then for any finite `P0`, `D` and
`r : E → ℝ`, both `HasBarrier` (weak `≥`, open-ball complement) and
`HasOpenBarrier` (strict `>`, closed-ball complement) are locally equivalent to
`P0 ⊆ D`, `r > 0` on `D`, midpoint closure of `D`, and the minimum-neighbor
jump condition, and universal barrier existence over all finite `P0` (for
either barrier variant) is equivalent to every move in `M` having infinite
order. -/
theorem strict_margin_barrier_classification
    {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y)
    (M : Finset E) {c : ℝ} (hc : 0 < c) :
    (∀ P0 D : Finset E, ∀ r : E → ℝ,
      P0 ⊆ D → (∀ q ∈ D, 0 < r q) →
      IsMidpointClosed M (D : Set E) →
      (∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
        min (r (q + e)) (r (q - e)) + c ≤ r q) →
      HasBarrier M c P0 D r) ∧
    (∀ P0 D : Finset E, ∀ r : E → ℝ,
      HasOpenBarrier M c P0 D r → midpointClosure M P0 ⊆ (D : Set E)) ∧
    ((∀ e ∈ M, ¬ IsOfFinAddOrder e) →
      ∀ (P0 : Finset E) (rMin : ℝ), 0 < rMin →
        ∃ (D : Finset E) (r : E → ℝ),
          (D : Set E) = midpointClosure M P0 ∧
          (∀ q ∈ D, rMin ≤ r q) ∧
          (∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
            (r (q + e) + r (q - e)) / 2 + 2 * c ≤ r q) ∧
          HasBarrier M c P0 D r) ∧
    ((∀ δ : ℝ, 0 < δ → ∃ z : E, z ≠ 0 ∧ dist z 0 < δ) →
      (∀ P0 D : Finset E, ∀ r : E → ℝ,
        (HasBarrier M c P0 D r ↔ HasOpenBarrier M c P0 D r) ∧
        (HasBarrier M c P0 D r ↔
          P0 ⊆ D ∧ (∀ q ∈ D, 0 < r q) ∧
          IsMidpointClosed M (D : Set E) ∧
          ∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
            min (r (q + e)) (r (q - e)) + c ≤ r q)) ∧
      ((∀ e ∈ M, ¬ IsOfFinAddOrder e) ↔
        ∀ P0 : Finset E, ∃ (D : Finset E) (r : E → ℝ), HasBarrier M c P0 D r) ∧
      ((∀ e ∈ M, ¬ IsOfFinAddOrder e) ↔
        ∀ P0 : Finset E, ∃ (D : Finset E) (r : E → ℝ), HasOpenBarrier M c P0 D r)) := by
  sorry

end ConcaveBarrier
