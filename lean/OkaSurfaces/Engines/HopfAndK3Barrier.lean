/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hopf Covering Discreteness, Concave Lattice Barrier, and Action Torus

Unconditional pure-Mathlib proofs of:
4. `hopf_covering_discreteness_and_fiber_finiteness` (Proposition 4.5);
5. `concave_lattice_barrier_and_sewing_margin` (Lemma 5.3 & Sections 5.2.3--5.2.4);
6. `action_torus_three_cycle_safety` (Section 5.3).
-/

@[expose] public section

namespace OkaSurfaces

open scoped BigOperators

/-! ### Engine 4: Primary Hopf Covering Discreteness & Fiber Finiteness -/

private lemma isClosed_of_uniform_sep {S : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro a ha
  rw [Metric.mem_closure_iff] at ha
  obtain ⟨x, hxS, hax⟩ := ha (δ / 2) (by linarith)
  by_cases hax_eq : a = x
  · exact hax_eq ▸ hxS
  · have hpos : 0 < dist a x := dist_pos.mpr hax_eq
    obtain ⟨y, hyS, hay⟩ := ha (min (δ / 2) (dist a x)) (lt_min (by linarith) hpos)
    have hxy_ne : x ≠ y := by
      intro hEq
      rw [← hEq] at hay
      exact lt_irrefl (dist a x) (lt_of_lt_of_le hay (min_le_right _ _))
    have h1 : δ ≤ dist x y := by
      simpa [dist_eq_norm] using hsep x hxS y hyS hxy_ne
    have h2 : dist x y ≤ dist x a + dist a y := dist_triangle x a y
    rw [dist_comm x a] at h2
    have hay' : dist a y < δ / 2 := lt_of_lt_of_le hay (min_le_left _ _)
    linarith

private lemma real_zpow_injective {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Function.Injective (fun n : ℤ => r ^ n) := by
  intro n1 n2 heq
  have hlog : Real.log (r ^ n1) = Real.log (r ^ n2) := congr_arg Real.log heq
  rw [Real.log_zpow, Real.log_zpow] at hlog
  have hlr : Real.log r ≠ 0 := ne_of_lt (Real.log_neg hr0 hr1)
  have hcast : (n1 : ℝ) = (n2 : ℝ) := mul_right_cancel₀ hlr hlog
  exact_mod_cast hcast

theorem hopf_covering_discreteness_and_fiber_finiteness_proof
    (lam mu c : ℂ) (m : ℕ)
    (hlam_pos : 0 < ‖lam‖) (hlam_le : ‖lam‖ ≤ ‖mu‖) (hmu_lt : ‖mu‖ < 1)
    (_hm : 1 ≤ m) (hres : c = 0 ∨ lam = mu ^ m) :
    (∀ p : ℂ × ℂ, hopfIter lam mu c m 0 p = p ∧
      hopfIter lam mu c m 1 p = hopfStep lam mu c m p ∧
      ∀ n k : ℤ, hopfIter lam mu c m (n + k) p =
        hopfIter lam mu c m n (hopfIter lam mu c m k p)) ∧
    (0 < min |Real.log ‖mu‖| (2 * Real.pi) ∧
      ∀ z1 ∈ hopfLattice mu, ∀ z2 ∈ hopfLattice mu, z1 ≠ z2 →
        min |Real.log ‖mu‖| (2 * Real.pi) ≤ ‖z1 - z2‖) ∧
    (∀ FU : Finset (ℂ × ℂ), (∀ p ∈ FU, p.2 ≠ 0) →
      let Ftilde : Set (ℂ × ℂ) :=
        { q | ∃ p ∈ FU, ∃ n : ℤ, (q.2, Complex.exp q.1) = hopfIter lam mu c m n p }
      let D : Set ℂ := Prod.fst '' Ftilde
      IsClosed D ∧
      (∀ d ∈ D, ∃ r : ℝ, 0 < r ∧ ∀ d' ∈ D, d' ≠ d → r ≤ ‖d' - d‖) ∧
      (∀ d : ℂ, { w : ℂ | (d, w) ∈ Ftilde }.Finite ∧
        { w : ℂ | (d, w) ∈ Ftilde }.ncard ≤ FU.card)) := by
  classical
  have hmu_pos : 0 < ‖mu‖ := lt_of_lt_of_le hlam_pos hlam_le
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hmu_ne : mu ≠ 0 := norm_pos_iff.mp hmu_pos
  have hmum_ne : mu ^ m ≠ 0 := pow_ne_zero m hmu_ne
  have hlog_neg : Real.log ‖mu‖ < 0 := Real.log_neg hmu_pos hmu_lt
  have hδ_pos : 0 < min |Real.log ‖mu‖| (2 * Real.pi) :=
    lt_min (abs_pos.mpr (ne_of_lt hlog_neg)) (by positivity)
  have hlat_sep : ∀ z1 ∈ hopfLattice mu, ∀ z2 ∈ hopfLattice mu, z1 ≠ z2 →
      min |Real.log ‖mu‖| (2 * Real.pi) ≤ ‖z1 - z2‖ := by
    intro z1 ⟨k1, n1, hz1⟩ z2 ⟨k2, n2, hz2⟩ hne
    by_cases hn : n1 = n2
    · subst hn
      have hk : k1 ≠ k2 := fun hEq => hne (by rw [hz1, hz2, hEq])
      have hdiff : z1 - z2 = (((k1 - k2 : ℤ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hz1, hz2]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have hk_ge : (1 : ℝ) ≤ |(k1 - k2 : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k1 - k2| := Int.one_le_abs (sub_ne_zero.mpr hk)
        exact_mod_cast h1
      have h2pi : 2 * Real.pi ≤ |(k1 - k2 : ℝ)| * (2 * Real.pi) := by nlinarith [Real.pi_pos]
      exact le_trans (min_le_right _ _) (by simpa using h2pi)
    · have hre : (z1 - z2).re = ((n1 - n2 : ℤ) : ℝ) * Real.log ‖mu‖ := by
        rw [hz1, hz2]
        simp [Complex.log_re]
        ring
      have h1 : |(z1 - z2).re| ≤ ‖z1 - z2‖ := Complex.abs_re_le_norm _
      rw [hre, abs_mul] at h1
      have hn_ge : (1 : ℝ) ≤ |((n1 - n2 : ℤ) : ℝ)| := by
        have h' : (1 : ℤ) ≤ |n1 - n2| := Int.one_le_abs (sub_ne_zero.mpr hn)
        exact_mod_cast h'
      have hmul : |Real.log ‖mu‖| ≤ |((n1 - n2 : ℤ) : ℝ)| * |Real.log ‖mu‖| := by
        nlinarith [abs_nonneg (Real.log ‖mu‖)]
      exact le_trans (min_le_left _ _) (le_trans hmul h1)
  refine ⟨?_, ⟨hδ_pos, hlat_sep⟩, ?_⟩
  · -- Part 1: ℤ-action
    intro p
    refine ⟨by simp [hopfIter], by simp [hopfIter, hopfStep], fun n k => ?_⟩
    rcases hres with rfl | rfl
    · ext
      · simp only [hopfIter, mul_zero, zero_mul, add_zero, zpow_add₀ hlam_ne]; ring
      · simp only [hopfIter, zpow_add₀ hmu_ne]; ring
    · ext
      · simp only [hopfIter]
        have h1 : (mu ^ m) ^ (n + k) = (mu ^ m) ^ n * (mu ^ m) ^ k := zpow_add₀ hmum_ne n k
        have h2 : (mu ^ m) ^ (n + k - 1) = (mu ^ m) ^ n * (mu ^ m) ^ (k - 1) := by
          rw [show n + k - 1 = n + (k - 1) by omega, zpow_add₀ hmum_ne]
        have h3 : (mu ^ m) ^ (n - 1) * (mu ^ k) ^ m = (mu ^ m) ^ (n + k - 1) := by
          have hpow : (mu ^ k) ^ m = (mu ^ m) ^ k := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
          rw [hpow, ← zpow_add₀ hmum_ne]
          congr 1; omega
        rw [h1, mul_pow]
        calc (mu ^ m) ^ n * (mu ^ m) ^ k * p.1 + ((n + k : ℤ) : ℂ) * c * (mu ^ m) ^ (n + k - 1) * p.2 ^ m
            = (mu ^ m) ^ n * (mu ^ m) ^ k * p.1 +
              (n : ℂ) * c * ((mu ^ m) ^ (n - 1) * (mu ^ k) ^ m) * p.2 ^ m +
              (k : ℂ) * c * ((mu ^ m) ^ n * (mu ^ m) ^ (k - 1)) * p.2 ^ m := by
                rw [h3, ← h2]; push_cast; ring
          _ = (mu ^ m) ^ n * ((mu ^ m) ^ k * p.1 + (k : ℂ) * c * (mu ^ m) ^ (k - 1) * p.2 ^ m) +
              (n : ℂ) * c * (mu ^ m) ^ (n - 1) * ((mu ^ k) ^ m * p.2 ^ m) := by ring
      · simp only [hopfIter, zpow_add₀ hmu_ne]; ring
  · -- Part 3: closed discreteness & fiber bound
    intro FU hFU
    dsimp only []
    set Ftilde : Set (ℂ × ℂ) :=
      { q | ∃ p ∈ FU, ∃ n : ℤ, (q.2, Complex.exp q.1) = hopfIter lam mu c m n p }
    set D : Set ℂ := Prod.fst '' Ftilde
    have hD_eq : D = ⋃ p ∈ FU, (fun z => Complex.log p.2 + z) '' hopfLattice mu := by
      ext d
      simp only [D, Ftilde, Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨d', w⟩, ⟨p, hp, n, heq⟩, rfl⟩
        have hexp : Complex.exp d' = mu ^ n * p.2 := by
          have := congr_arg Prod.snd heq; simpa [hopfIter] using this
        have hexp_rhs : Complex.exp (Complex.log p.2 + (n : ℂ) * Complex.log mu) = mu ^ n * p.2 := by
          rw [Complex.exp_add, Complex.exp_log (hFU p hp), Complex.exp_int_mul, Complex.exp_log hmu_ne, mul_comm]
        rw [← hexp_rhs, Complex.exp_eq_exp_iff_exists_int] at hexp
        obtain ⟨k, hk⟩ := hexp
        refine ⟨p, hp, (k : ℂ) * (2 * Real.pi * Complex.I) + (n : ℂ) * Complex.log mu, ⟨k, n, rfl⟩, ?_⟩
        linear_combination -hk
      · rintro ⟨p, hp, z, ⟨k, n, rfl⟩, rfl⟩
        refine ⟨(Complex.log p.2 + ((k : ℂ) * (2 * Real.pi * Complex.I) + (n : ℂ) * Complex.log mu),
          (hopfIter lam mu c m n p).1), ⟨p, hp, n, ?_⟩, rfl⟩
        apply Prod.ext
        · rfl
        · dsimp only [hopfIter]
          rw [Complex.exp_add, Complex.exp_log (hFU p hp), Complex.exp_add,
              Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul,
              Complex.exp_int_mul, Complex.exp_log hmu_ne, mul_comm]
    have htrans_closed : ∀ p ∈ FU, IsClosed ((fun z => Complex.log p.2 + z) '' hopfLattice mu) := by
      intro p _
      refine isClosed_of_uniform_sep hδ_pos ?_
      rintro _ ⟨z1, hz1, rfl⟩ _ ⟨z2, hz2, rfl⟩ hne
      have hz_ne : z1 ≠ z2 := fun h => hne (by rw [h])
      have hsub : (Complex.log p.2 + z1) - (Complex.log p.2 + z2) = z1 - z2 := by ring
      rw [hsub]
      exact hlat_sep z1 hz1 z2 hz2 hz_ne
    have hD_closed : IsClosed D := by
      rw [hD_eq]
      exact Set.Finite.isClosed_biUnion FU.finite_toSet htrans_closed
    have hD_disc : ∀ d ∈ D, ∃ r : ℝ, 0 < r ∧ ∀ d' ∈ D, d' ≠ d → r ≤ ‖d' - d‖ := by
      intro d _
      have hex : ∀ p : ℂ × ℂ, p ∈ FU →
          ∃ rp : ℝ, 0 < rp ∧ ∀ d' ∈ (fun z => Complex.log p.2 + z) '' hopfLattice mu,
            d' ≠ d → rp ≤ ‖d' - d‖ := by
        intro p hp
        by_cases hmem : d ∈ (fun z => Complex.log p.2 + z) '' hopfLattice mu
        · refine ⟨min |Real.log ‖mu‖| (2 * Real.pi), hδ_pos, ?_⟩
          obtain ⟨z0, hz0, rfl⟩ := hmem
          rintro _ ⟨z1, hz1, rfl⟩ hne
          have hz_ne : z1 ≠ z0 := fun h => hne (by rw [h])
          have hsub : (Complex.log p.2 + z1) - (Complex.log p.2 + z0) = z1 - z0 := by ring
          rw [hsub]
          exact hlat_sep z1 hz1 z0 hz0 hz_ne
        · have hopen : IsOpen (((fun z => Complex.log p.2 + z) '' hopfLattice mu)ᶜ) :=
            (htrans_closed p hp).isOpen_compl
          obtain ⟨rp, hrp_pos, hball⟩ := Metric.isOpen_iff.mp hopen d hmem
          refine ⟨rp, hrp_pos, fun d' hd' _ => ?_⟩
          by_contra hlt
          push Not at hlt
          have : d' ∈ Metric.ball d rp := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
          exact hball this hd'
      choose rf hrf using hex
      by_cases hFU_ne : FU.Nonempty
      · have hne_img : (FU.attach.image (fun x => rf x.1 x.2)).Nonempty := by
          obtain ⟨p, hp⟩ := hFU_ne
          exact ⟨rf p hp, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
        let rmin : ℝ := (FU.attach.image (fun x => rf x.1 x.2)).min' hne_img
        have hrmin_pos : 0 < rmin := by
          have hmem := Finset.min'_mem (FU.attach.image (fun x => rf x.1 x.2)) hne_img
          obtain ⟨⟨p, hp⟩, _, heq⟩ := Finset.mem_image.mp hmem
          dsimp only [rmin]
          rw [← heq]
          exact (hrf p hp).1
        refine ⟨rmin, hrmin_pos, fun d' hd' hne => ?_⟩
        rw [hD_eq] at hd'
        simp only [Set.mem_iUnion, exists_prop] at hd'
        obtain ⟨p, hp, hd'p⟩ := hd'
        have hle : rmin ≤ rf p hp :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
        exact le_trans hle ((hrf p hp).2 d' hd'p hne)
      · rw [Finset.not_nonempty_iff_eq_empty] at hFU_ne
        refine ⟨1, one_pos, fun d' hd' _ => ?_⟩
        rw [hD_eq, hFU_ne] at hd'; simp at hd'
    refine ⟨hD_closed, hD_disc, fun d => ?_⟩
    -- Fiber bound: each p ∈ FU contributes at most one n : ℤ hence at most one w : ℂ
    have huniq_n : ∀ p ∈ FU, ∀ n1 n2 : ℤ,
        Complex.exp d = mu ^ n1 * p.2 → Complex.exp d = mu ^ n2 * p.2 → n1 = n2 := by
      intro p hp n1 n2 h1 h2
      have heq : mu ^ n1 * p.2 = mu ^ n2 * p.2 := h1.symm.trans h2
      have hmu_eq : mu ^ n1 = mu ^ n2 := mul_right_cancel₀ (hFU p hp) heq
      have hnorm : ‖mu‖ ^ n1 = ‖mu‖ ^ n2 := by
        simpa [norm_zpow] using congr_arg norm hmu_eq
      exact real_zpow_injective hmu_pos hmu_lt hnorm
    let fMap : (ℂ × ℂ) → ℂ := fun p =>
      if h : ∃ n : ℤ, Complex.exp d = mu ^ n * p.2 then
        (hopfIter lam mu c m (Classical.choose h) p).1
      else 0
    have hsub : { w : ℂ | (d, w) ∈ Ftilde } ⊆ ((FU.image fMap : Finset ℂ) : Set ℂ) := by
      intro w ⟨p, hp, n, heq⟩
      have hexp : Complex.exp d = mu ^ n * p.2 := by
        have := congr_arg Prod.snd heq; simpa [hopfIter] using this
      have hex : ∃ n' : ℤ, Complex.exp d = mu ^ n' * p.2 := ⟨n, hexp⟩
      have hn_eq : Classical.choose hex = n := huniq_n p hp _ n (Classical.choose_spec hex) hexp
      have hw_eq : w = fMap p := by
        simp only [fMap, hex, ↓reduceDIte, hn_eq]
        exact congr_arg Prod.fst heq
      rw [hw_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem fMap hp)
    refine ⟨(FU.image fMap).finite_toSet.subset hsub, ?_⟩
    calc { w : ℂ | (d, w) ∈ Ftilde }.ncard
        ≤ ((FU.image fMap : Finset ℂ) : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (FU.image fMap).finite_toSet
      _ = (FU.image fMap).card := Set.ncard_coe_finset _
      _ ≤ FU.card := Finset.card_image_le

/-! ### Engine 5: Concave Lattice Barrier, Sewing Margin, and Neck-Disc Tilt Avoidance -/

private lemma exists_coset_reps {E : Type*} [AddCommGroup E] (u v : E) (P0 : Finset E) :
    ∃ Reps : Finset E,
      (∀ q1 ∈ Reps, ∀ q2 ∈ Reps, (∃ a b : ℤ, q1 - q2 = a • u + b • v) → q1 = q2) ∧
      (∀ p ∈ P0, ∃ q0 ∈ Reps, ∃ a b : ℤ, p = q0 + a • u + b • v) := by
  classical
  induction P0 using Finset.induction with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨Reps, huniq, hcov⟩ := ih
    by_cases hex : ∃ q0 ∈ Reps, ∃ a b : ℤ, p = q0 + a • u + b • v
    · refine ⟨Reps, huniq, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hex
      · exact hcov x hxs
    · refine ⟨insert p Reps, ?_, ?_⟩
      · intro q1 hq1 q2 hq2 ⟨a, b, hab⟩
        rcases Finset.mem_insert.mp hq1 with rfl | h1 <;> rcases Finset.mem_insert.mp hq2 with rfl | h2
        · rfl
        · exfalso
          exact hex ⟨q2, h2, a, b, by
            calc q1 = q2 + (q1 - q2) := by abel
              _ = q2 + a • u + b • v := by rw [hab]; abel⟩
        · exfalso
          exact hex ⟨q1, h1, -a, -b, by
            have hneg : q2 - q1 = (-a) • u + (-b) • v := by
              rw [neg_zsmul, neg_zsmul, ← neg_add, ← hab]; abel
            calc q2 = q1 + (q2 - q1) := by abel
              _ = q1 + (-a) • u + (-b) • v := by rw [hneg]; abel⟩
        · exact huniq q1 h1 q2 h2 ⟨a, b, hab⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ⟨x, Finset.mem_insert_self _ _, 0, 0, by simp⟩
        · obtain ⟨q0, hq0, a, b, hEq⟩ := hcov x hxs
          exact ⟨q0, Finset.mem_insert_of_mem hq0, a, b, hEq⟩

theorem concave_lattice_barrier_and_sewing_margin_proof :
    (∀ {E : Type*} [AddCommGroup E] (d : TransInvMetric E) (u v : E),
      (∀ a b : ℤ, a • u + b • v = 0 → a = 0 ∧ b = 0) →
      ∀ P0 : Finset E,
        ∃ (D : Finset E) (r : E → ℝ) (ε0 : ℝ),
          P0 ⊆ D ∧ (∀ q ∈ D, 2 ≤ r q) ∧ 0 < ε0 ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∀ x : E,
            (∀ q ∈ D, ε * r q ≤ d.dist x q) →
            ∀ e : E, (e = u ∨ e = v) →
              (∀ q ∈ D, ε * (r q + 1 / 2) ≤ d.dist (x + e) q) ∨
              (∀ q ∈ D, ε * (r q + 1 / 2) ≤ d.dist (x - e) q)) ∧
    (∀ {E : Type*} [AddCommGroup E] (d : TransInvMetric E)
        (ε C1 η rq : ℝ) (y y' q : E),
      0 < ε → C1 * η < ε / 4 →
      ε * rq + 3 * ε / 8 ≤ d.dist y q → d.dist y' y ≤ C1 * η →
      ε * rq + ε / 8 ≤ d.dist y' q) ∧
    (∀ (α Ux tx : ℂ) (lam d Rdisc : ℝ) (F : Finset (ℂ × ℂ)),
      0 < lam → 0 < d → 0 < Rdisc → Ux ≠ 0 →
      ‖Ux‖ < lam * d / 2 → ‖α / Ux‖ < lam * d / 2 → (Ux, tx) ∉ F →
      ∃ δ : ℂ, ‖δ‖ < ‖Ux‖ / (2 * Rdisc) ∧
        ∀ t : ℂ, ‖t - tx‖ ≤ Rdisc →
          let Ut := Ux + δ * (t - tx)
          Ut ≠ 0 ∧ ‖Ut‖ < lam * d ∧ ‖α / Ut‖ < lam * d ∧ (Ut, t) ∉ F) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Concave Lattice Barrier (Lemma 5.3)
    intro E _ d u v hind P0
    by_cases hP0 : P0 = ∅
    · subst hP0
      exact ⟨∅, fun _ => 2, 1, by simp, by simp, one_pos, fun _ _ _ _ _ _ => Or.inl (by simp)⟩
    obtain ⟨Reps, hReps_uniq, hReps_cov⟩ := exists_coset_reps u v P0
    have hcoords : ∀ p : E, p ∈ P0 → ∃ q0 ∈ Reps, ∃ a b : ℤ, p = q0 + a • u + b • v := hReps_cov
    let coordBound : E → ℕ := fun p =>
      if h : p ∈ P0 then
        max (Classical.choose (Classical.choose_spec (hcoords p h)).2).natAbs
            (Classical.choose (Classical.choose_spec (Classical.choose_spec (hcoords p h)).2)).natAbs
      else 0
    let B : ℕ := P0.sup coordBound
    let rect : Finset (ℤ × ℤ) := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)
    let D : Finset E := Reps.biUnion fun q0 => rect.image fun ij => q0 + ij.1 • u + ij.2 • v
    let R : ℝ := 2 * (B : ℝ) ^ 2 + 2
    have hP0_sub : P0 ⊆ D := by
      intro p hp
      set q0 := Classical.choose (hcoords p hp)
      have hq0 : q0 ∈ Reps := (Classical.choose_spec (hcoords p hp)).1
      set a := Classical.choose (Classical.choose_spec (hcoords p hp)).2
      set b := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcoords p hp)).2)
      have hp_eq : p = q0 + a • u + b • v :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcoords p hp)).2)
      have hle_B : coordBound p ≤ B := Finset.le_sup (f := coordBound) hp
      have hcb : coordBound p = max a.natAbs b.natAbs := by
        simp only [coordBound, hp, ↓reduceDIte]; rfl
      have ha_le : a.natAbs ≤ B := le_trans (le_max_left _ _) (hcb ▸ hle_B)
      have hb_le : b.natAbs ≤ B := le_trans (le_max_right _ _) (hcb ▸ hle_B)
      have ha_mem : a ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
        rw [Finset.mem_Icc]; omega
      have hb_mem : b ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.mem_biUnion]
      refine ⟨q0, hq0, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, hp_eq.symm⟩⟩
    have hrepr_uniq : ∀ {q0 q0' : E} {i j i' j' : ℤ},
        q0 ∈ Reps → q0' ∈ Reps →
        q0 + i • u + j • v = q0' + i' • u + j' • v →
        q0 = q0' ∧ i = i' ∧ j = j' := by
      intro q0 q0' i j i' j' hq0 hq0' heq
      have hdiff : q0 - q0' = (i' - i) • u + (j' - j) • v := by
        rw [sub_zsmul, sub_zsmul]
        have h1 : q0 + i • u + j • v - (q0' + i • u + j • v) =
            q0' + i' • u + j' • v - (q0' + i • u + j • v) := congr_arg (· - (q0' + i • u + j • v)) heq
        have hl : q0 + i • u + j • v - (q0' + i • u + j • v) = q0 - q0' := by abel
        have hr : q0' + i' • u + j' • v - (q0' + i • u + j • v) = (i' • u - i • u) + (j' • v - j • v) := by abel
        rw [hl, hr] at h1; simpa [sub_eq_add_neg] using h1
      have hq_eq : q0 = q0' := hReps_uniq q0 hq0 q0' hq0' ⟨i' - i, j' - j, hdiff⟩
      subst hq_eq
      rw [sub_self] at hdiff
      obtain ⟨hi, hj⟩ := hind (i' - i) (j' - j) hdiff.symm
      exact ⟨rfl, by omega, by omega⟩
    let r : E → ℝ := fun q =>
      if h : ∃ q0 ∈ Reps, ∃ i j : ℤ, q = q0 + i • u + j • v then
        let i := Classical.choose (Classical.choose_spec h).2
        let j := Classical.choose (Classical.choose_spec (Classical.choose_spec h).2)
        R - (i : ℝ) ^ 2 - (j : ℝ) ^ 2
      else 2
    have hr_val : ∀ {q0 : E} {i j : ℤ}, q0 ∈ Reps →
        r (q0 + i • u + j • v) = R - (i : ℝ) ^ 2 - (j : ℝ) ^ 2 := by
      intro q0 i j hq0
      have hex : ∃ q0' ∈ Reps, ∃ i' j' : ℤ, q0 + i • u + j • v = q0' + i' • u + j' • v :=
        ⟨q0, hq0, i, j, rfl⟩
      simp only [r, hex, ↓reduceDIte]
      set q0' := Classical.choose hex
      have hq0' : q0' ∈ Reps := (Classical.choose_spec hex).1
      set i' := Classical.choose (Classical.choose_spec hex).2
      set j' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex).2)
      have heq' : q0 + i • u + j • v = q0' + i' • u + j' • v :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex).2)
      obtain ⟨_, hi, hj⟩ := hrepr_uniq hq0 hq0' heq'
      change R - (i' : ℝ) ^ 2 - (j' : ℝ) ^ 2 = R - (i : ℝ) ^ 2 - (j : ℝ) ^ 2
      rw [← hi, ← hj]
    have hr_ge2 : ∀ q ∈ D, 2 ≤ r q := by
      intro q hq
      obtain ⟨q0, hq0, hq_img⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq_img
      rw [hr_val hq0]
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      rw [Finset.mem_Icc] at hi hj
      have hi_sq : (i : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
        have : |(i : ℝ)| ≤ (B : ℝ) := abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
        nlinarith [sq_abs (i : ℝ), abs_nonneg (i : ℝ)]
      have hj_sq : (j : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
        have : |(j : ℝ)| ≤ (B : ℝ) := abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
        nlinarith [sq_abs (j : ℝ), abs_nonneg (j : ℝ)]
      dsimp only [R]; linarith
    have hr_leR : ∀ q ∈ D, r q ≤ R := by
      intro q hq
      obtain ⟨q0, hq0, hq_img⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hq_img
      rw [hr_val hq0]
      nlinarith [sq_nonneg (i : ℝ), sq_nonneg (j : ℝ)]
    -- Finite shifted set S and positive minimum distance δ_min
    let S : Finset E :=
      D.image (· + u) ∪ D.image (· - u) ∪ D.image (· + v) ∪ D.image (· - v)
    let pairs : Finset (E × E) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
    let δmin : ℝ :=
      if h : pairs.Nonempty then
        (pairs.image (fun p => d.dist p.1 p.2)).min' (h.image _)
      else 1
    have hδmin_pos : 0 < δmin := by
      dsimp only [δmin]
      split_ifs with h
      · have hmem := Finset.min'_mem (pairs.image (fun p => d.dist p.1 p.2)) (h.image _)
        obtain ⟨⟨s1, s2⟩, hp_mem, heq⟩ := Finset.mem_image.mp hmem
        rw [← heq]
        exact d.dist_pos s1 s2 (Finset.mem_filter.mp hp_mem).2
      · exact one_pos
    have hδmin_le : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → δmin ≤ d.dist s1 s2 := by
      intro s1 hs1 s2 hs2 hne
      have hp : (s1, s2) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, hne⟩
      have hne_p : pairs.Nonempty := ⟨(s1, s2), hp⟩
      simp only [δmin, hne_p, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(s1, s2), hp, rfl⟩)
    let ε0 : ℝ := δmin / (4 * (R + 1))
    have hR1_pos : 0 < R + 1 := by dsimp only [R]; positivity
    have hε0_pos : 0 < ε0 := div_pos hδmin_pos (by positivity)
    refine ⟨D, r, ε0, hP0_sub, hr_ge2, hε0_pos, ?_⟩
    intro ε ⟨hε_pos, hε_lt⟩ x hxK e he
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨qpos, hqpos_D, hpos_lt⟩, ⟨qneg, hqneg_D, hneg_lt⟩⟩ := hboth
    have hdist_pos : d.dist x (qpos - e) < ε * (r qpos + 1 / 2) := by
      have : d.dist x (qpos - e) = d.dist (x + e) qpos := by
        have := d.dist_add_right x (qpos - e) e
        rw [sub_add_cancel] at this
        exact this.symm
      rwa [this]
    have hdist_neg : d.dist x (qneg + e) < ε * (r qneg + 1 / 2) := by
      have : d.dist x (qneg + e) = d.dist (x - e) qneg := by
        have := d.dist_add_right (x - e) qneg e
        rwa [sub_add_cancel] at this
      rwa [this]
    have hqpos_memS : qpos - e ∈ S := by
      rcases he with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqpos_D)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqpos_D)
    have hqneg_memS : qneg + e ∈ S := by
      rcases he with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hqneg_D)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqneg_D))
    have htri : d.dist (qpos - e) (qneg + e) < δmin := by
      have h1 : d.dist (qpos - e) (qneg + e) ≤ d.dist (qpos - e) x + d.dist x (qneg + e) :=
        d.dist_triangle _ _ _
      rw [d.dist_symm (qpos - e) x] at h1
      have h2 : ε * (r qpos + 1 / 2) < ε * (R + 1) := by nlinarith [hr_leR qpos hqpos_D]
      have h3 : ε * (r qneg + 1 / 2) < ε * (R + 1) := by nlinarith [hr_leR qneg hqneg_D]
      have h4 : 2 * ε * (R + 1) < δmin := by
        have hmul := mul_lt_mul_of_pos_right hε_lt (show 0 < 4 * (R + 1) by positivity)
        have hcancel : ε0 * (4 * (R + 1)) = δmin := div_mul_cancel₀ _ (by positivity)
        linarith
      linarith
    have hq_eq : qpos - e = qneg + e := by
      by_contra hne
      linarith [hδmin_le _ hqpos_memS _ hqneg_memS hne]
    set q := qpos - e
    have hqp : qpos = q + e := by simp [q]
    have hqn : qneg = q - e := by rw [hq_eq]; abel
    obtain ⟨q0p, hq0p, hqp_img⟩ := Finset.mem_biUnion.mp hqpos_D
    obtain ⟨⟨ip, jp⟩, hijp, hqp_eq⟩ := Finset.mem_image.mp hqp_img
    obtain ⟨q0n, hq0n, hqn_img⟩ := Finset.mem_biUnion.mp hqneg_D
    obtain ⟨⟨in_, jn⟩, hijn, hqn_eq⟩ := Finset.mem_image.mp hqn_img
    obtain ⟨hip, hjp⟩ := Finset.mem_product.mp hijp
    obtain ⟨hin, hjn⟩ := Finset.mem_product.mp hijn
    rw [Finset.mem_Icc] at hip hjp hin hjn
    -- Show q ∈ D and strict concavity r q = 1 + (r qpos + r qneg) / 2
    have hq_in_D_and_conc : q ∈ D ∧ r q = 1 + (r qpos + r qneg) / 2 := by
      rcases he with heu | hev
      · have heq_uv : q0p + ip • u + jp • v = q0n + (in_ + 2) • u + jn • v := by
          have : qpos = qneg + (2 : ℤ) • u := by rw [hqp, hqn, heu, two_zsmul]; abel
          rw [← hqp_eq, ← hqn_eq] at this
          rw [this, add_zsmul]; abel
        obtain ⟨rfl, hip_eq, hjp_eq⟩ := hrepr_uniq hq0p hq0n heq_uv
        have hq_form : q = q0p + (in_ + 1) • u + jn • v := by
          have : q = qneg + u := by rw [hqn, heu]; abel
          rw [this, ← hqn_eq, add_zsmul, one_zsmul]; abel
        have hq_mem : q ∈ D := by
          rw [hq_form, Finset.mem_biUnion]
          refine ⟨q0p, hq0p, Finset.mem_image.mpr ⟨(in_ + 1, jn), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
          · rw [Finset.mem_Icc]; omega
          · rw [Finset.mem_Icc]; omega
        refine ⟨hq_mem, ?_⟩
        rw [hq_form, ← hqp_eq, ← hqn_eq, hr_val hq0p, hr_val hq0p, hr_val hq0p, hip_eq, hjp_eq]
        push_cast; ring
      · have heq_uv : q0p + ip • u + jp • v = q0n + in_ • u + (jn + 2) • v := by
          have : qpos = qneg + (2 : ℤ) • v := by rw [hqp, hqn, hev, two_zsmul]; abel
          rw [← hqp_eq, ← hqn_eq] at this
          rw [this, add_zsmul]; abel
        obtain ⟨rfl, hip_eq, hjp_eq⟩ := hrepr_uniq hq0p hq0n heq_uv
        have hq_form : q = q0p + in_ • u + (jn + 1) • v := by
          have : q = qneg + v := by rw [hqn, hev]; abel
          rw [this, ← hqn_eq, add_zsmul, one_zsmul]; abel
        have hq_mem : q ∈ D := by
          rw [hq_form, Finset.mem_biUnion]
          refine ⟨q0p, hq0p, Finset.mem_image.mpr ⟨(in_, jn + 1), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
          · rw [Finset.mem_Icc]; omega
          · rw [Finset.mem_Icc]; omega
        refine ⟨hq_mem, ?_⟩
        rw [hq_form, ← hqp_eq, ← hqn_eq, hr_val hq0p, hr_val hq0p, hr_val hq0p, hip_eq, hjp_eq]
        push_cast; ring
    have hxq_ge : ε * r q ≤ d.dist x q := hxK q hq_in_D_and_conc.1
    have hxq_lt1 : d.dist x q < ε * (r qpos + 1 / 2) := hdist_pos
    have hxq_lt2 : d.dist x q < ε * (r qneg + 1 / 2) := by rwa [← hq_eq] at hdist_neg
    have hconc := hq_in_D_and_conc.2
    nlinarith
  · -- Part 2: Sewing margin renewal
    intro E _ d ε C1 η rq y y' q hε hC1 hmargin hshift
    have htri := d.dist_triangle y y' q
    rw [d.dist_symm y y'] at htri
    linarith
  · -- Part 3: Neck-disc tilt avoidance
    intro α Ux tx lam d Rdisc F hlam hd hRdisc hUx_ne hUx_lt hα_lt hnotmem
    have hUx_pos : 0 < ‖Ux‖ := norm_pos_iff.mpr hUx_ne
    let ρ : ℝ := ‖Ux‖ / (2 * Rdisc)
    have hρ_pos : 0 < ρ := div_pos hUx_pos (by positivity)
    let Bad : Finset ℂ := F.image (fun p => (p.1 - Ux) / (p.2 - tx))
    let seq : ℕ → ℂ := fun n => (((ρ / ((n : ℝ) + 2)) : ℝ) : ℂ)
    have hseq_inj : Function.Injective seq := by
      intro n1 n2 heq
      have hre : ρ / ((n1 : ℝ) + 2) = ρ / ((n2 : ℝ) + 2) := Complex.ofReal_injective heq
      have h1 : (0 : ℝ) < (n1 : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < (n2 : ℝ) + 2 := by positivity
      have hmul : (n1 : ℝ) + 2 = (n2 : ℝ) + 2 := by
        have := (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp hre
        nlinarith
      have : (n1 : ℝ) = (n2 : ℝ) := by linarith
      exact_mod_cast this
    have hex_n : ∃ n : ℕ, seq n ∉ Bad := by
      by_contra hall
      push Not at hall
      have hcard : (Finset.range (Bad.card + 1)).card ≤ Bad.card := by
        calc (Finset.range (Bad.card + 1)).card
            = ((Finset.range (Bad.card + 1)).image seq).card :=
              (Finset.card_image_of_injective _ hseq_inj).symm
          _ ≤ Bad.card := Finset.card_le_card (fun z hz => by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
              exact hall k)
      rw [Finset.card_range] at hcard
      omega
    obtain ⟨n0, hn0⟩ := hex_n
    let δ : ℂ := seq n0
    have hδ_lt : ‖δ‖ < ρ := by
      have hden : (1 : ℝ) < (n0 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n0]
      simp only [δ, seq, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (div_pos hρ_pos (by positivity))]
      exact div_lt_self hρ_pos hden
    refine ⟨δ, hδ_lt, fun t ht => ?_⟩
    dsimp only []
    set Ut : ℂ := Ux + δ * (t - tx)
    have hshift_lt : ‖δ * (t - tx)‖ < ‖Ux‖ / 2 := by
      rw [norm_mul]
      calc ‖δ‖ * ‖t - tx‖
          ≤ ‖δ‖ * Rdisc := mul_le_mul_of_nonneg_left ht (norm_nonneg δ)
        _ < ρ * Rdisc := mul_lt_mul_of_pos_right hδ_lt hRdisc
        _ = ‖Ux‖ / 2 := by dsimp only [ρ]; field_simp [ne_of_gt hRdisc]
    have hUt_gt : ‖Ux‖ / 2 < ‖Ut‖ := by
      have h1 : ‖Ux‖ ≤ ‖Ut‖ + ‖δ * (t - tx)‖ := by
        have := norm_sub_le Ut (δ * (t - tx))
        simpa [Ut] using this
      linarith
    have hUt_ne : Ut ≠ 0 := norm_pos_iff.mp (by linarith)
    have hUt_lt : ‖Ut‖ < lam * d := by
      have h1 : ‖Ut‖ ≤ ‖Ux‖ + ‖δ * (t - tx)‖ := norm_add_le _ _
      linarith
    have hαUt_lt : ‖α / Ut‖ < lam * d := by
      rw [norm_div]
      have hα_div : ‖α‖ / ‖Ux‖ < lam * d / 2 := by simpa [norm_div] using hα_lt
      have h1 : ‖α‖ < (lam * d / 2) * ‖Ux‖ := (div_lt_iff₀ hUx_pos).mp hα_div
      rw [div_lt_iff₀ (norm_pos_iff.mpr hUt_ne)]
      nlinarith [mul_pos hlam hd]
    have havoid : (Ut, t) ∉ F := by
      intro hmem
      by_cases ht_eq : t = tx
      · subst ht_eq
        have : Ut = Ux := by simp [Ut]
        rw [this] at hmem
        exact hnotmem hmem
      · have ht_ne : t - tx ≠ 0 := sub_ne_zero.mpr ht_eq
        have hδ_eq : (Ut - Ux) / (t - tx) = δ := by
          dsimp only [Ut]; rw [add_sub_cancel_left]; exact mul_div_cancel_right₀ δ ht_ne
        exact hn0 (Finset.mem_image.mpr ⟨(Ut, t), hmem, hδ_eq⟩)
    exact ⟨hUt_ne, hUt_lt, hαUt_lt, havoid⟩

/-! ### Engine 6: Action-Torus Three-Cycle Safety & Conserved-Action Margin -/

theorem action_torus_three_cycle_safety_proof :
    (∀ {A : Type*} [AddCommGroup A],
      Function.Bijective (fun p : A × A => (p.1, p.2)) ∧
      Function.Bijective (fun p : A × A => (p.1, p.1 + p.2)) ∧
      Function.Bijective (fun p : A × A => (p.2, p.1 + p.2))) ∧
    (∀ {A B : Type*} [AddCommGroup A] (h1 h2 : B → A) (F1 F2 F3 : Finset A),
      (∀ a : A × A, { b : B | (h1 b, h2 b) = a }.Finite) →
      { b : B | (h1 b ∈ F1 ∧ h2 b ∈ F2) ∨
                (h1 b ∈ F1 ∧ h1 b + h2 b ∈ F3) ∨
                (h2 b ∈ F2 ∧ h1 b + h2 b ∈ F3) }.Finite) ∧
    (∀ {M : Type*} [MetricSpace M] (Fstar : Set M) (a0 aAct aNom : M) (ℓ : ℝ),
      0 < ℓ → (∀ f ∈ Fstar, ℓ ≤ dist a0 f) →
      dist aAct a0 < ℓ / 8 → dist aNom aAct < ℓ / 8 →
      ∀ f ∈ Fstar, 3 * ℓ / 4 < dist aNom f ∧ ℓ / 4 < dist aNom f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _
    refine ⟨Function.bijective_id, ?_, ?_⟩
    · refine Function.bijective_iff_has_inverse.mpr ⟨fun q => (q.1, q.2 - q.1), ?_, ?_⟩
      · intro ⟨x, y⟩; ext <;> simp
      · intro ⟨x, y⟩; ext <;> simp
    · refine Function.bijective_iff_has_inverse.mpr ⟨fun q => (q.2 - q.1, q.1), ?_, ?_⟩
      · intro ⟨x, y⟩; ext <;> simp
      · intro ⟨x, y⟩; ext <;> simp
  · intro A B _ h1 h2 F1 F2 F3 hfin
    have hpre : ∀ (φ : A × A → A × A), Function.Bijective φ →
        ∀ (S : Set (A × A)), S.Finite →
        { b : B | φ (h1 b, h2 b) ∈ S }.Finite := by
      intro φ hbij S hS
      have hinv_fin : (φ ⁻¹' S).Finite := hS.preimage hbij.injective.injOn
      have heq : { b : B | φ (h1 b, h2 b) ∈ S } = ⋃ a ∈ φ ⁻¹' S, { b : B | (h1 b, h2 b) = a } := by
        ext b; simp
      rw [heq]
      exact hinv_fin.biUnion fun a _ => hfin a
    have h12 : { b : B | h1 b ∈ F1 ∧ h2 b ∈ F2 }.Finite := by
      have := hpre (fun p : A × A => (p.1, p.2)) Function.bijective_id
        ((F1 ×ˢ F2 : Finset (A × A)) : Set (A × A)) (F1 ×ˢ F2).finite_toSet
      simpa [Finset.mem_product] using this
    have h13 : { b : B | h1 b ∈ F1 ∧ h1 b + h2 b ∈ F3 }.Finite := by
      have hbij : Function.Bijective (fun p : A × A => (p.1, p.1 + p.2)) :=
        Function.bijective_iff_has_inverse.mpr
          ⟨fun q => (q.1, q.2 - q.1), fun ⟨x, y⟩ => by ext <;> simp, fun ⟨x, y⟩ => by ext <;> simp⟩
      have := hpre _ hbij ((F1 ×ˢ F3 : Finset (A × A)) : Set (A × A)) (F1 ×ˢ F3).finite_toSet
      simpa [Finset.mem_product] using this
    have h23 : { b : B | h2 b ∈ F2 ∧ h1 b + h2 b ∈ F3 }.Finite := by
      have hbij : Function.Bijective (fun p : A × A => (p.2, p.1 + p.2)) :=
        Function.bijective_iff_has_inverse.mpr
          ⟨fun q => (q.2 - q.1, q.1), fun ⟨x, y⟩ => by ext <;> simp, fun ⟨x, y⟩ => by ext <;> simp⟩
      have := hpre _ hbij ((F2 ×ˢ F3 : Finset (A × A)) : Set (A × A)) (F2 ×ˢ F3).finite_toSet
      simpa [Finset.mem_product] using this
    exact ((h12.union h13).union h23).subset (fun b hb => by
      rcases hb with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
  · intro M _ Fstar a0 aAct aNom ℓ hℓ h0 hAct hNom f hf
    have h1 : dist a0 f ≤ dist a0 aAct + dist aAct f := dist_triangle a0 aAct f
    have h2 : dist aAct f ≤ dist aAct aNom + dist aNom f := dist_triangle aAct aNom f
    rw [dist_comm a0 aAct] at h1
    rw [dist_comm aAct aNom] at h2
    have h3 : ℓ ≤ dist a0 f := h0 f hf
    constructor <;> linarith

end OkaSurfaces
