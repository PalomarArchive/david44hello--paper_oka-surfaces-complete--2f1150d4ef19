-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

end ConcaveBarrier
end

namespace ConcaveBarrier

universe u

open scoped BigOperators

section Helpers

private lemma subset_midpointClosure {E : Type u} [AddCommGroup E]
    (M P0 : Finset E) : (P0 : Set E) ⊆ midpointClosure M P0 := by
  intro p hp
  simp only [midpointClosure, Set.mem_iInter]
  intro S hS _
  exact hS hp

private lemma isMidpointClosed_midpointClosure {E : Type u} [AddCommGroup E]
    (M P0 : Finset E) : IsMidpointClosed M (midpointClosure M P0) := by
  intro q e he hqp hqm
  simp only [midpointClosure, Set.mem_iInter] at hqp hqm ⊢
  intro S hS hcl
  exact hcl q e he (hqp S hS hcl) (hqm S hS hcl)

private lemma midpointClosure_subset {E : Type u} [AddCommGroup E]
    {M P0 : Finset E} {S : Set E} (hsub : (P0 : Set E) ⊆ S)
    (hcl : IsMidpointClosed M S) : midpointClosure M P0 ⊆ S := by
  intro x hx
  simp only [midpointClosure, Set.mem_iInter] at hx
  exact hx S hsub hcl

private lemma dist_translate_sub {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y) (x q e : E) :
    dist x (q - e) = dist (x + e) q := by
  have h := hinv x (q - e) e
  rw [sub_add_cancel] at h
  exact h.symm

private lemma dist_translate_add {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y) (x q e : E) :
    dist x (q + e) = dist (x - e) q := by
  have h := hinv (x - e) q e
  rw [sub_add_cancel] at h
  exact h

private lemma dist_add_self_right {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y) (q z : E) :
    dist (q + z) q = dist z 0 := by
  have h := hinv z 0 q
  rw [zero_add, add_comm z q] at h
  exact h

private lemma hasOpenBarrier_of_hasBarrier {E : Type u} [AddCommGroup E] [MetricSpace E]
    {M : Finset E} {c : ℝ} {P0 D : Finset E} {r : E → ℝ}
    (h : HasBarrier M c P0 D r) : HasOpenBarrier M c P0 D r := by
  rcases h with ⟨hsub, hrpos, ε0, hε0, hbar⟩
  exact ⟨hsub, hrpos, ε0, hε0, fun ε hε x hx e he =>
    hbar ε hε x (fun q hq => le_of_lt (hx q hq)) e he⟩

/-- Part 1: combinatorial sufficiency of midpoint closure plus the
minimum-neighbor jump condition. -/
private lemma hasBarrier_of_combinatorial {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y)
    (M : Finset E) {c : ℝ} (hc : 0 < c)
    (P0 D : Finset E) (r : E → ℝ)
    (hsub : P0 ⊆ D) (hrpos : ∀ q ∈ D, 0 < r q)
    (hmid : IsMidpointClosed M (D : Set E))
    (hjump : ∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
      min (r (q + e)) (r (q - e)) + c ≤ r q) :
    HasBarrier M c P0 D r := by
  classical
  refine ⟨hsub, hrpos, ?_⟩
  by_cases hDne : D.Nonempty
  · let Rmax : ℝ := D.sup' hDne r
    have hRmax_pos : 0 < Rmax := by
      obtain ⟨q0, hq0⟩ := hDne
      exact lt_of_lt_of_le (hrpos q0 hq0) (Finset.le_sup' r hq0)
    have hr_le : ∀ q ∈ D, r q ≤ Rmax := fun q hq => Finset.le_sup' r hq
    let S : Finset E := M.biUnion fun e => D.image (· - e) ∪ D.image (· + e)
    let pairs : Finset (E × E) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    let δS : ℝ :=
      if h : pairs.Nonempty then
        (pairs.image fun p => dist p.1 p.2).min' (h.image _)
      else 1
    have hδS_pos : 0 < δS := by
      dsimp only [δS]
      split_ifs with h
      · have hmem := Finset.min'_mem (pairs.image fun p => dist p.1 p.2) (h.image _)
        obtain ⟨⟨s1, s2⟩, hp, heq⟩ := Finset.mem_image.mp hmem
        rw [← heq]
        exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      · exact one_pos
    have hδS_le : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → δS ≤ dist s1 s2 := by
      intro s1 hs1 s2 hs2 hne
      have hp : (s1, s2) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, hne⟩
      have hne_p : pairs.Nonempty := ⟨(s1, s2), hp⟩
      simp only [δS, hne_p, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(s1, s2), hp, rfl⟩)
    let ε0 : ℝ := δS / (2 * (Rmax + c))
    have hε0_pos : 0 < ε0 := div_pos hδS_pos (by positivity)
    refine ⟨ε0, hε0_pos, ?_⟩
    intro ε ⟨hε_pos, hε_lt⟩ x hx e he
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨qpos, hqpos_D, hpos_lt⟩, ⟨qneg, hqneg_D, hneg_lt⟩⟩ := hboth
    have hdist_pos : dist x (qpos - e) < ε * (r qpos + c) := by
      rwa [dist_translate_sub hinv]
    have hdist_neg : dist x (qneg + e) < ε * (r qneg + c) := by
      rwa [dist_translate_add hinv]
    have hqpos_S : qpos - e ∈ S :=
      Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hqpos_D)⟩
    have hqneg_S : qneg + e ∈ S :=
      Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqneg_D)⟩
    have htri : dist (qpos - e) (qneg + e) < δS := by
      have h1 : dist (qpos - e) (qneg + e) ≤ dist (qpos - e) x + dist x (qneg + e) :=
        dist_triangle _ _ _
      rw [dist_comm (qpos - e) x] at h1
      have h2 : ε * (r qpos + c) ≤ ε * (Rmax + c) := by nlinarith [hr_le qpos hqpos_D]
      have h3 : ε * (r qneg + c) ≤ ε * (Rmax + c) := by nlinarith [hr_le qneg hqneg_D]
      have h4 : 2 * ε * (Rmax + c) < δS := by
        have hmul := mul_lt_mul_of_pos_right hε_lt (show 0 < 2 * (Rmax + c) by positivity)
        have hcancel : ε0 * (2 * (Rmax + c)) = δS := div_mul_cancel₀ _ (by positivity)
        linarith
      linarith
    have hq_eq : qpos - e = qneg + e := by
      by_contra hne
      linarith [hδS_le _ hqpos_S _ hqneg_S hne]
    set q : E := qpos - e
    have hqp : q + e = qpos := by simp [q]
    have hqn : q - e = qneg := by
      have : q = qneg + e := hq_eq
      rw [this]; abel
    have hq_D : q ∈ D := hmid q e he (hqp ▸ hqpos_D) (hqn ▸ hqneg_D)
    have hqj : min (r (q + e)) (r (q - e)) + c ≤ r q :=
      hjump q hq_D e he (hqp ▸ hqpos_D) (hqn ▸ hqneg_D)
    have hxq_ge : ε * r q ≤ dist x q := hx q hq_D
    have hxq_lt_p : dist x q < ε * (r (q + e) + c) := by simpa [hqp] using hdist_pos
    have hxq_lt_n : dist x q < ε * (r (q - e) + c) := by
      rw [hqn, hq_eq]
      exact hdist_neg
    rcases le_total (r (q + e)) (r (q - e)) with hle | hle
    · rw [min_eq_left hle] at hqj
      nlinarith
    · rw [min_eq_right hle] at hqj
      nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hDne
    subst hDne
    exact ⟨1, one_pos, fun _ _ _ _ _ _ => Or.inl (by simp)⟩

/-- Part 2 core: even the weakened open-barrier condition forces midpoint
closure of `D` (without requiring nondiscreteness). -/
private lemma isMidpointClosed_of_hasOpenBarrier {E : Type u} [AddCommGroup E] [MetricSpace E]
    {M : Finset E} {c : ℝ} (hc : 0 < c) {P0 D : Finset E} {r : E → ℝ}
    (h : HasOpenBarrier M c P0 D r) : IsMidpointClosed M (D : Set E) := by
  classical
  rcases h with ⟨_, hrpos, ε0, hε0, hbar⟩
  intro q e he hqp hqm
  by_contra hq_not
  have hDne : D.Nonempty := ⟨q + e, hqp⟩
  let Rmax : ℝ := D.sup' hDne r
  have hRmax_pos : 0 < Rmax :=
    lt_of_lt_of_le (hrpos (q + e) hqp) (Finset.le_sup' r hqp)
  let δ : ℝ := (D.image fun d => dist q d).min' (hDne.image _)
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem (D.image fun d => dist q d) (hDne.image _)
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hmem
    dsimp only [δ]
    rw [← heq]
    exact dist_pos.mpr fun hEq => hq_not (hEq ▸ hd)
  let ε : ℝ := min (ε0 / 2) (δ / (2 * Rmax))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < ε0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hq_out : ∀ d ∈ D, ε * r d < dist q d := by
    intro d hd
    have hd_ge : δ ≤ dist q d :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)
    have hr_le : r d ≤ Rmax := Finset.le_sup' r hd
    have hε_le : ε ≤ δ / (2 * Rmax) := min_le_right _ _
    have hprod : ε * Rmax ≤ δ / 2 := by
      calc ε * Rmax ≤ (δ / (2 * Rmax)) * Rmax :=
            mul_le_mul_of_nonneg_right hε_le (le_of_lt hRmax_pos)
        _ = δ / 2 := by
            rw [div_mul_eq_mul_div, mul_comm δ Rmax, mul_comm (2 : ℝ) Rmax,
              mul_div_mul_left _ _ (ne_of_gt hRmax_pos)]
    have h1 : ε * r d ≤ ε * Rmax := mul_le_mul_of_nonneg_left hr_le (le_of_lt hε_pos)
    linarith
  rcases hbar ε ⟨hε_pos, hε_lt⟩ q hq_out e he with hL | hR
  · have h0 := hL (q + e) hqp
    rw [dist_self] at h0
    have hpos : 0 < ε * (r (q + e) + c) := mul_pos hε_pos (by linarith [hrpos (q + e) hqp])
    linarith
  · have h0 := hR (q - e) hqm
    rw [dist_self] at h0
    have hpos : 0 < ε * (r (q - e) + c) := mul_pos hε_pos (by linarith [hrpos (q - e) hqm])
    linarith

/-- Part 4 local necessity: in a nondiscrete translation-invariant metric,
`HasOpenBarrier` forces the minimum-neighbor jump `min (r (q+e)) (r (q-e)) + c ≤ r q`. -/
private lemma min_jump_of_hasOpenBarrier {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y)
    (hnd : ∀ δ : ℝ, 0 < δ → ∃ z : E, z ≠ 0 ∧ dist z 0 < δ)
    {M : Finset E} {c : ℝ} {P0 D : Finset E} {r : E → ℝ}
    (h : HasOpenBarrier M c P0 D r) :
    ∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
      min (r (q + e)) (r (q - e)) + c ≤ r q := by
  classical
  rcases h with ⟨_, hrpos, ε0, hε0, hbar⟩
  intro q hq e he hqp hqm
  by_contra hlt
  push Not at hlt
  let η : ℝ := (min (r (q + e)) (r (q - e)) + c - r q) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hqη_pos : 0 < r q + η := by linarith [hrpos q hq]
  have hlt_p : r q + η < r (q + e) + c := by
    have : min (r (q + e)) (r (q - e)) ≤ r (q + e) := min_le_left _ _
    dsimp only [η]; linarith
  have hlt_n : r q + η < r (q - e) + c := by
    have : min (r (q + e)) (r (q - e)) ≤ r (q - e) := min_le_right _ _
    dsimp only [η]; linarith
  let Rmax : ℝ := D.sup' ⟨q, hq⟩ r
  have hRmax_pos : 0 < Rmax :=
    lt_of_lt_of_le (hrpos q hq) (Finset.le_sup' r hq)
  let δmin : ℝ :=
    if hne : (D.erase q).Nonempty then
      ((D.erase q).image fun d => dist q d).min' (hne.image _)
    else 1
  have hδmin_pos : 0 < δmin := by
    dsimp only [δmin]
    split_ifs with hne
    · have hmem := Finset.min'_mem ((D.erase q).image fun d => dist q d) (hne.image _)
      obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact dist_pos.mpr (Finset.ne_of_mem_erase hd).symm
    · exact one_pos
  have hδmin_le : ∀ d ∈ D, d ≠ q → δmin ≤ dist q d := by
    intro d hd hne
    have hmem : d ∈ D.erase q := Finset.mem_erase.mpr ⟨hne, hd⟩
    have hnon : (D.erase q).Nonempty := ⟨d, hmem⟩
    simp only [δmin, hnon, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  let δ : ℝ := min (ε0 * (r q + η)) (δmin * (r q + η) / (r q + η + Rmax))
  have hδ_pos : 0 < δ := lt_min (mul_pos hε0 hqη_pos) (div_pos (mul_pos hδmin_pos hqη_pos) (by linarith))
  obtain ⟨z, hz_ne, hz_lt⟩ := hnd δ hδ_pos
  have hz_pos : 0 < dist z 0 := dist_pos.mpr hz_ne
  let ε : ℝ := dist z 0 / (r q + η)
  have hε_pos : 0 < ε := div_pos hz_pos hqη_pos
  have hε_lt : ε < ε0 := by
    have h1 : dist z 0 < ε0 * (r q + η) := lt_of_lt_of_le hz_lt (min_le_left _ _)
    exact (div_lt_iff₀ hqη_pos).mpr h1
  let x : E := q + z
  have hx_out : ∀ d ∈ D, ε * r d < dist x d := by
    intro d hd
    by_cases hdq : d = q
    · subst hdq
      have hdist : dist x d = dist z 0 := dist_add_self_right hinv d z
      have heq : ε * (r d + η) = dist z 0 := div_mul_cancel₀ _ (ne_of_gt hqη_pos)
      rw [hdist, ← heq]
      nlinarith
    · have htri : dist q d ≤ dist q x + dist x d := dist_triangle q x d
      have hqx : dist q x = dist z 0 := by rw [dist_comm]; exact dist_add_self_right hinv q z
      have hd_ge : δmin ≤ dist q d := hδmin_le d hd hdq
      have hbound : dist z 0 < δmin * (r q + η) / (r q + η + Rmax) :=
        lt_of_lt_of_le hz_lt (min_le_right _ _)
      have hden_pos : 0 < r q + η + Rmax := by linarith
      have hmul : dist z 0 * (r q + η + Rmax) < δmin * (r q + η) :=
        (lt_div_iff₀ hden_pos).mp hbound
      have hεR : ε * Rmax < δmin - dist z 0 := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hqη_pos]
        linarith
      have hr_le : r d ≤ Rmax := Finset.le_sup' r hd
      have hεr : ε * r d ≤ ε * Rmax := mul_le_mul_of_nonneg_left hr_le (le_of_lt hε_pos)
      linarith
  rcases hbar ε ⟨hε_pos, hε_lt⟩ x hx_out e he with hL | hR
  · have h0 := hL (q + e) hqp
    have hdist : dist (x + e) (q + e) = dist z 0 := by
      have h1 : x + e = (q + e) + z := by dsimp only [x]; abel
      rw [h1]
      exact dist_add_self_right hinv (q + e) z
    have heq : ε * (r q + η) = dist z 0 := div_mul_cancel₀ _ (ne_of_gt hqη_pos)
    rw [hdist, ← heq] at h0
    nlinarith
  · have h0 := hR (q - e) hqm
    have hdist : dist (x - e) (q - e) = dist z 0 := by
      have h1 : x - e = (q - e) + z := by dsimp only [x]; abel
      rw [h1]
      exact dist_add_self_right hinv (q - e) z
    have heq : ε * (r q + η) = dist z 0 := div_mul_cancel₀ _ (ne_of_gt hqη_pos)
    rw [hdist, ← heq] at h0
    nlinarith

/-- Part 4 global necessity: in a nondiscrete translation-invariant metric,
existence of an open barrier for every finite `P0` forces every move in `M`
to have infinite order. -/
private lemma infinite_order_of_all_open_barriers {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y)
    (hnd : ∀ δ : ℝ, 0 < δ → ∃ z : E, z ≠ 0 ∧ dist z 0 < δ)
    {M : Finset E} {c : ℝ} (hc : 0 < c)
    (hall : ∀ P0 : Finset E, ∃ (D : Finset E) (r : E → ℝ), HasOpenBarrier M c P0 D r) :
    ∀ e ∈ M, ¬ IsOfFinAddOrder e := by
  classical
  intro e he hfin
  set k : ℕ := addOrderOf e
  have hk_pos : 0 < k := addOrderOf_pos_iff.mpr hfin
  have hk_zero : k • e = 0 := addOrderOf_nsmul_eq_zero e
  let P0 : Finset E := (Finset.range k).image fun j : ℕ => j • e
  have hP0_ne : P0.Nonempty :=
    ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, zero_nsmul e⟩⟩
  have hP0_add : ∀ p ∈ P0, p + e ∈ P0 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hj_lt : j < k := Finset.mem_range.mp hj
    by_cases hlast : j + 1 < k
    · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hlast, succ_nsmul e j⟩
    · have hjk : j + 1 = k := by omega
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, ?_⟩
      rw [zero_nsmul, ← hk_zero, ← hjk, succ_nsmul]
  have hP0_sub : ∀ p ∈ P0, p - e ∈ P0 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hj_lt : j < k := Finset.mem_range.mp hj
    cases j with
    | zero =>
      refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hsum : (k - 1) • e + e = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ k), hk_zero]
      rw [zero_nsmul]
      exact eq_sub_of_add_eq hsum
    | succ j' =>
      refine Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr (by omega), ?_⟩
      rw [succ_nsmul, add_sub_cancel_right]
  obtain ⟨D, r, hbar⟩ := hall P0
  obtain ⟨q, hqP0, hqmin⟩ := Finset.exists_min_image P0 r hP0_ne
  have hsub : P0 ⊆ D := hbar.1
  have hqD : q ∈ D := hsub hqP0
  have hqpP0 : q + e ∈ P0 := hP0_add q hqP0
  have hqmP0 : q - e ∈ P0 := hP0_sub q hqP0
  have hjump := min_jump_of_hasOpenBarrier hinv hnd hbar q hqD e he (hsub hqpP0) (hsub hqmP0)
  have hle_p : r q ≤ r (q + e) := hqmin (q + e) hqpP0
  have hle_m : r q ≤ r (q - e) := hqmin (q - e) hqmP0
  have hle_min : r q ≤ min (r (q + e)) (r (q - e)) := le_min hle_p hle_m
  linarith

/-- Finiteness of `ℤ ⧸ (ℤ ∙ a)` for any nonzero integer `a`. -/
private lemma finite_int_quotient_span {a : ℤ} (ha : a ≠ 0) :
    Finite (ℤ ⧸ Submodule.span ℤ ({a} : Set ℤ)) := by
  set n : ℕ := a.natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr ha
  have hn_zpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
  have hn_mem : (n : ℤ) ∈ Submodule.span ℤ ({a} : Set ℤ) := by
    rw [Submodule.mem_span_singleton]
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by rw [one_smul]; exact hpos⟩
    · exact ⟨-1, by rw [neg_smul, one_smul]; linarith⟩
  let f : Fin n → ℤ ⧸ Submodule.span ℤ ({a} : Set ℤ) :=
    fun j => Submodule.Quotient.mk (j.1 : ℤ)
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      have hrem_nonneg : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (ne_of_gt hn_zpos)
      have hrem_lt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn_zpos
      let j : Fin n := ⟨(x % (n : ℤ)).toNat, by omega⟩
      refine ⟨j, ?_⟩
      change Submodule.Quotient.mk (j.1 : ℤ) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      have hj : (j.1 : ℤ) = x % (n : ℤ) := Int.toNat_of_nonneg hrem_nonneg
      have hdiv := Int.mul_ediv_add_emod x (n : ℤ)
      have hdiff : (j.1 : ℤ) - x = (-(x / (n : ℤ))) • (n : ℤ) := by
        rw [smul_eq_mul]; linarith
      rw [hdiff]
      exact Submodule.smul_mem _ _ hn_mem
  exact Finite.of_surjective f hf_surj

/-- The `ℤ`-submodule generated by a finite set in an `AddCommGroup` is finitely generated. -/
private lemma module_finite_closure_finset {E : Type u} [AddCommGroup E] (S : Finset E) :
    Module.Finite ℤ (AddSubgroup.closure (S : Set E)) := by
  classical
  let H := AddSubgroup.closure (S : Set E)
  let T : Finset H := S.attach.image fun x => ⟨x.1, AddSubgroup.subset_closure x.2⟩
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hsub : H ≤ (Submodule.span ℤ (T : Set H)).toAddSubgroup.map H.subtype := by
    rw [AddSubgroup.closure_le]
    intro s hs
    refine ⟨⟨s, AddSubgroup.subset_closure hs⟩, ?_, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩))
  obtain ⟨y, hy, hyEq⟩ := hsub hx
  have hxy : y = ⟨x, hx⟩ := Subtype.ext hyEq
  exact hxy ▸ hy

private def sqNormInt {n : ℕ} (y : Fin n → ℤ) : ℤ :=
  ∑ j : Fin n, (y j) ^ 2

private lemma sqNormInt_nonneg {n : ℕ} (y : Fin n → ℤ) : 0 ≤ sqNormInt y :=
  Finset.sum_nonneg fun j _ => sq_nonneg (y j)

private lemma sqNormInt_pos_of_ne_zero {n : ℕ} {y : Fin n → ℤ} (hy : y ≠ 0) :
    1 ≤ sqNormInt y := by
  have hex : ∃ j : Fin n, y j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (funext hall)
  obtain ⟨j0, hj0⟩ := hex
  have hj0_sq : 1 ≤ (y j0) ^ 2 := by
    have hcases : y j0 ≤ -1 ∨ 1 ≤ y j0 := by omega
    rcases hcases with h | h <;> nlinarith
  have hle : (y j0) ^ 2 ≤ ∑ j : Fin n, (y j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ j0)
  exact le_trans hj0_sq hle

private lemma sqNormInt_parallelogram {n : ℕ} (y w : Fin n → ℤ) :
    sqNormInt (y + w) + sqNormInt (y - w) = 2 * sqNormInt y + 2 * sqNormInt w := by
  unfold sqNormInt
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Part 3: when every move in `M` has infinite order, `midpointClosure M P0`
is finite and itself supports a strictly concave `HasBarrier` with arbitrary
positive floor `rMin` and concavity gap at least `2 * c`. -/
private lemma minimal_concave_barrier_of_infinite_order
    {E : Type u} [AddCommGroup E] [MetricSpace E]
    (hinv : ∀ x y a : E, dist (x + a) (y + a) = dist x y)
    (M : Finset E) {c : ℝ} (hc : 0 < c)
    (hinf : ∀ e ∈ M, ¬ IsOfFinAddOrder e)
    (P0 : Finset E) (rMin : ℝ) (hrMin : 0 < rMin) :
    ∃ (D : Finset E) (r : E → ℝ),
      (D : Set E) = midpointClosure M P0 ∧
      (∀ q ∈ D, rMin ≤ r q) ∧
      (∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
        (r (q + e) + r (q - e)) / 2 + 2 * c ≤ r q) ∧
      HasBarrier M c P0 D r := by
  classical
  let H : AddSubgroup E := AddSubgroup.closure ((P0 ∪ M : Finset E) : Set E)
  have hP0_H : ∀ p ∈ P0, p ∈ H := fun p hp =>
    AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ hp))
  have hM_H : ∀ e ∈ M, e ∈ H := fun e he =>
    AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ he))
  have : Module.Finite ℤ H := module_finite_closure_finset (P0 ∪ M)
  obtain ⟨n, ι, hFintype, p, hp, k, ⟨eEquiv⟩⟩ :=
    Module.equiv_free_prod_directSum (R := ℤ) (M := H)
  let : Fintype ι := hFintype
  -- Torsion factor is finite
  let Tor : Type := DirectSum ι fun i : ι => ℤ ⧸ Submodule.span ℤ ({p i ^ k i} : Set ℤ)
  have hT_fin : Finite Tor := by
    have : ∀ i : ι, Finite (ℤ ⧸ Submodule.span ℤ ({p i ^ k i} : Set ℤ)) := fun i =>
      finite_int_quotient_span (pow_ne_zero (k i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ Submodule.span ℤ ({p i ^ k i} : Set ℤ))
      (DFinsupp.equivFunOnFintype).symm
  -- Free lattice projection π : H →+ (Fin n → ℤ)
  let π : H →+ (Fin n → ℤ) :=
    { toFun := fun h j => (eEquiv h).1 j
      map_zero' := by ext j; simp
      map_add' := fun h1 h2 => by ext j; simp }
  -- Kernel of π is finite, so every element in ker π has finite additive order in E
  have hker_fin : Finite { h : H // π h = 0 } := by
    let f : { h : H // π h = 0 } → Tor := fun h => (eEquiv h.1).2
    have hf_inj : Function.Injective f := by
      intro h1 h2 heq
      apply Subtype.ext
      apply eEquiv.injective
      apply Prod.ext
      · ext j
        have h1j : (eEquiv h1.1).1 j = 0 := congrFun h1.2 j
        have h2j : (eEquiv h2.1).1 j = 0 := congrFun h2.2 j
        rw [h1j, h2j]
      · exact heq
    exact Finite.of_injective f hf_inj
  have hker_tor : ∀ h : H, π h = 0 → IsOfFinAddOrder (h : E) := by
    intro h hh
    let K : AddSubgroup H := π.ker
    have : Finite K := hker_fin
    have hfinK : IsOfFinAddOrder (⟨h, hh⟩ : K) := isOfFinAddOrder_of_finite _
    exact (H.subtype.comp K.subtype).isOfFinAddOrder hfinK
  have hM_proj_ne : ∀ e (he : e ∈ M), π ⟨e, hM_H e he⟩ ≠ 0 := by
    intro e he hzero
    exact hinf e he (hker_tor ⟨e, hM_H e he⟩ hzero)
  -- Bound B = max_{p ∈ P0} ‖π(p)‖² (or 0 if P0 is empty)
  let fB : { x // x ∈ P0 } → ℤ := fun x => sqNormInt (π ⟨x.1, hP0_H x.1 x.2⟩)
  let B : ℤ :=
    if h : P0.Nonempty then
      (P0.attach.image fB).max' ((Finset.attach_nonempty_iff.mpr h).image fB)
    else 0
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    split_ifs with hne
    · have hmem_ne := hne
      obtain ⟨p0, hp0⟩ := hmem_ne
      have hle : fB ⟨p0, hp0⟩ ≤
          (P0.attach.image fB).max' ((Finset.attach_nonempty_iff.mpr hne).image fB) :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨⟨p0, hp0⟩, Finset.mem_attach _ _, rfl⟩)
      exact le_trans (sqNormInt_nonneg _) hle
    · exact le_rfl
  have hP0_le_B : ∀ p (hp : p ∈ P0), sqNormInt (π ⟨p, hP0_H p hp⟩) ≤ B := by
    intro p hp
    have hne : P0.Nonempty := ⟨p, hp⟩
    simp only [B, hne, ↓reduceDIte]
    exact Finset.le_max' _ (fB ⟨p, hp⟩)
      (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
  -- Euclidean ball pullback D_ball ⊆ E
  let D_ball : Set E := { x : E | ∃ hx : x ∈ H, sqNormInt (π ⟨x, hx⟩) ≤ B }
  have hP0_sub_ball : (P0 : Set E) ⊆ D_ball := fun p hp =>
    ⟨hP0_H p hp, hP0_le_B p hp⟩
  have hball_mid : IsMidpointClosed M D_ball := by
    rintro q e he ⟨hqp_H, hqp_B⟩ ⟨hqm_H, hqm_B⟩
    have hq_H : q ∈ H := by
      have : q = (q + e) - e := by abel
      rw [this]
      exact H.sub_mem hqp_H (hM_H e he)
    refine ⟨hq_H, ?_⟩
    have hpar := sqNormInt_parallelogram (π ⟨q, hq_H⟩) (π ⟨e, hM_H e he⟩)
    have hadd : π ⟨q, hq_H⟩ + π ⟨e, hM_H e he⟩ = π ⟨q + e, hqp_H⟩ := by
      rw [← map_add]; rfl
    have hsub' : π ⟨q, hq_H⟩ - π ⟨e, hM_H e he⟩ = π ⟨q - e, hqm_H⟩ := by
      rw [← map_sub]; rfl
    rw [hadd, hsub'] at hpar
    have he_nonneg : 0 ≤ sqNormInt (π ⟨e, hM_H e he⟩) := sqNormInt_nonneg _
    linarith
  have hball_fin : D_ball.Finite := by
    let box : Set (Fin n → ℤ) := { y | ∀ j : Fin n, y j ∈ Finset.Icc (-B) B }
    have hbox_fin : box.Finite := by
      let boxF : Set (Fin n → ℤ) := Set.pi Set.univ fun _ : Fin n => ((Finset.Icc (-B) B : Finset ℤ) : Set ℤ)
      have h1 : boxF.Finite := Set.Finite.pi fun _ => (Finset.Icc (-B) B).finite_toSet
      exact h1.subset fun y hy j _ => Finset.mem_coe.mpr (hy j)
    let U : Set ((Fin n → ℤ) × Tor) := box ×ˢ Set.univ
    have hU_fin : U.Finite := hbox_fin.prod Set.finite_univ
    let φ : H → (Fin n → ℤ) × Tor := fun h => (π h, (eEquiv h).2)
    have hφ_inj : Function.Injective φ := by
      intro h1 h2 heq
      apply eEquiv.injective
      apply Prod.ext
      · ext j
        exact congrFun (congrArg Prod.fst heq) j
      · exact congrArg (Prod.snd : (Fin n → ℤ) × Tor → Tor) heq
    let subH : Set H := { h : H | sqNormInt (π h) ≤ B }
    have hsubH_maps : Set.MapsTo φ subH U := by
      intro h hh
      refine ⟨?_, Set.mem_univ _⟩
      intro j
      change π h j ∈ Finset.Icc (-B) B
      rw [Finset.mem_Icc]
      have hjsq : (π h j) ^ 2 ≤ B :=
        le_trans (Finset.single_le_sum (fun i _ => sq_nonneg (π h i)) (Finset.mem_univ j)) hh
      have h1 : -(B + 1) < π h j := by nlinarith
      have h2 : π h j < B + 1 := by nlinarith
      omega
    have hsubH_fin : subH.Finite := hU_fin.preimage (hφ_inj.injOn) |>.subset hsubH_maps
    have hDball_eq : D_ball = Subtype.val '' subH := by
      ext x
      simp only [D_ball, subH, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
    rw [hDball_eq]
    exact hsubH_fin.image _
  -- Hence midpointClosure M P0 is finite!
  have hmc_sub_ball : midpointClosure M P0 ⊆ D_ball :=
    midpointClosure_subset hP0_sub_ball hball_mid
  have hmc_fin : (midpointClosure M P0).Finite := hball_fin.subset hmc_sub_ball
  let D : Finset E := hmc_fin.toFinset
  have hD_coe : (D : Set E) = midpointClosure M P0 := Set.Finite.coe_toFinset hmc_fin
  have hP0_sub_D : P0 ⊆ D := by
    intro p hp
    rw [← Finset.mem_coe, hD_coe]
    exact subset_midpointClosure M P0 hp
  have hD_mid : IsMidpointClosed M (D : Set E) := by
    rw [hD_coe]
    exact isMidpointClosed_midpointClosure M P0
  -- Concave quadratic radius profile
  let r : E → ℝ := fun x =>
    if hx : x ∈ H then
      rMin + 2 * c * ((B : ℝ) - (sqNormInt (π ⟨x, hx⟩) : ℝ))
    else rMin
  have hr_ge : ∀ q ∈ D, rMin ≤ r q := by
    intro q hq
    have hq_ball : q ∈ D_ball := hmc_sub_ball (hD_coe ▸ Finset.mem_coe.mpr hq)
    obtain ⟨hq_H, hq_B⟩ := hq_ball
    simp only [r, hq_H, ↓reduceDIte]
    have hq_Br : (sqNormInt (π ⟨q, hq_H⟩) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hq_B
    nlinarith
  have hr_pos : ∀ q ∈ D, 0 < r q := fun q hq => lt_of_lt_of_le hrMin (hr_ge q hq)
  have hr_conc : ∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
      (r (q + e) + r (q - e)) / 2 + 2 * c ≤ r q := by
    intro q hq e he hqp hqm
    have hq_H : q ∈ H := (hmc_sub_ball (hD_coe ▸ Finset.mem_coe.mpr hq)).1
    have hqp_H : q + e ∈ H := (hmc_sub_ball (hD_coe ▸ Finset.mem_coe.mpr hqp)).1
    have hqm_H : q - e ∈ H := (hmc_sub_ball (hD_coe ▸ Finset.mem_coe.mpr hqm)).1
    simp only [r, hq_H, hqp_H, hqm_H, ↓reduceDIte]
    have hpar := sqNormInt_parallelogram (π ⟨q, hq_H⟩) (π ⟨e, hM_H e he⟩)
    have hadd : π ⟨q, hq_H⟩ + π ⟨e, hM_H e he⟩ = π ⟨q + e, hqp_H⟩ := by
      rw [← map_add]; rfl
    have hsub' : π ⟨q, hq_H⟩ - π ⟨e, hM_H e he⟩ = π ⟨q - e, hqm_H⟩ := by
      rw [← map_sub]; rfl
    rw [hadd, hsub'] at hpar
    have hpar_r :
        (sqNormInt (π ⟨q + e, hqp_H⟩) : ℝ) + (sqNormInt (π ⟨q - e, hqm_H⟩) : ℝ) =
          2 * (sqNormInt (π ⟨q, hq_H⟩) : ℝ) + 2 * (sqNormInt (π ⟨e, hM_H e he⟩) : ℝ) := by
      exact_mod_cast hpar
    have he_ge1 : (1 : ℝ) ≤ (sqNormInt (π ⟨e, hM_H e he⟩) : ℝ) := by
      exact_mod_cast sqNormInt_pos_of_ne_zero (hM_proj_ne e he)
    nlinarith
  have hr_jump : ∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
      min (r (q + e)) (r (q - e)) + c ≤ r q := by
    intro q hq e he hqp hqm
    have hc' := hr_conc q hq e he hqp hqm
    have hmin_le : min (r (q + e)) (r (q - e)) ≤ (r (q + e) + r (q - e)) / 2 := by
      rcases le_total (r (q + e)) (r (q - e)) with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle]; linarith
    linarith
  have hbar : HasBarrier M c P0 D r :=
    hasBarrier_of_combinatorial hinv M hc P0 D r hP0_sub_D hr_pos hD_mid hr_jump
  exact ⟨D, r, hD_coe, hr_ge, hr_conc, hbar⟩

end Helpers

end ConcaveBarrier

@[expose] public section

namespace ConcaveBarrier

universe u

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
  refine ⟨hasBarrier_of_combinatorial hinv M hc, ?_, minimal_concave_barrier_of_infinite_order hinv M hc, ?_⟩
  · intro P0 D r hopen
    exact midpointClosure_subset (Finset.coe_subset.mpr hopen.1)
      (isMidpointClosed_of_hasOpenBarrier hc hopen)
  · intro hnd
    refine ⟨?_, ?_, ?_⟩
    · intro P0 D r
      have hcomb_iff : HasOpenBarrier M c P0 D r →
          P0 ⊆ D ∧ (∀ q ∈ D, 0 < r q) ∧ IsMidpointClosed M (D : Set E) ∧
          ∀ q ∈ D, ∀ e ∈ M, q + e ∈ D → q - e ∈ D →
            min (r (q + e)) (r (q - e)) + c ≤ r q := fun hopen =>
        ⟨hopen.1, hopen.2.1, isMidpointClosed_of_hasOpenBarrier hc hopen,
          min_jump_of_hasOpenBarrier hinv hnd hopen⟩
      refine ⟨⟨hasOpenBarrier_of_hasBarrier, fun hopen => ?_⟩,
              ⟨fun hbar => hcomb_iff (hasOpenBarrier_of_hasBarrier hbar),
               fun ⟨hsub, hrpos, hmid, hjump⟩ =>
                 hasBarrier_of_combinatorial hinv M hc P0 D r hsub hrpos hmid hjump⟩⟩
      obtain ⟨hsub, hrpos, hmid, hjump⟩ := hcomb_iff hopen
      exact hasBarrier_of_combinatorial hinv M hc P0 D r hsub hrpos hmid hjump
    · constructor
      · intro hinf P0
        obtain ⟨D, r, _, _, _, hbar⟩ :=
          minimal_concave_barrier_of_infinite_order hinv M hc hinf P0 1 one_pos
        exact ⟨D, r, hbar⟩
      · intro hall
        exact infinite_order_of_all_open_barriers hinv hnd hc fun P0 =>
          let ⟨D, r, hbar⟩ := hall P0
          ⟨D, r, hasOpenBarrier_of_hasBarrier hbar⟩
    · constructor
      · intro hinf P0
        obtain ⟨D, r, _, _, _, hbar⟩ :=
          minimal_concave_barrier_of_infinite_order hinv M hc hinf P0 1 one_pos
        exact ⟨D, r, hasOpenBarrier_of_hasBarrier hbar⟩
      · exact infinite_order_of_all_open_barriers hinv hnd hc

end ConcaveBarrier
