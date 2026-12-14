/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonhyperbolic Orbifolds, Stein Puncture, and Base-Change Factorization

Unconditional pure-Mathlib proofs of:
1. `orbifold_nonhyperbolic_classification` (Section 3, Theorem 3(4));
2. `stein_puncture_avoidance_and_jacobian` (Proposition 2.1);
3. `orbifold_base_change_factorization_and_adjunction` (Lemma 3.1 & Appendix A.2).
-/

@[expose] public section

namespace OkaSurfaces

open scoped BigOperators

/-! ### Engine 1: Exact Classification of Nonhyperbolic 1D Complex Orbifolds -/

private lemma sum_ge_half_length {ms : List ℕ} (hge : ∀ m ∈ ms, 2 ≤ m) :
    (ms.length : ℚ) / 2 ≤ (ms.map (fun m : ℕ => (1 : ℚ) - 1 / (m : ℚ))).sum := by
  induction ms with
  | nil => simp
  | cons a t ih =>
    have ha : 2 ≤ a := hge a (List.mem_cons_self ..)
    have ht : ∀ m ∈ t, 2 ≤ m := fun m hm => hge m (List.mem_cons_of_mem _ hm)
    have ha_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hinv : (1 : ℚ) / (a : ℚ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < (a : ℚ)) (by norm_num : (0 : ℚ) < 2)]
      linarith
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih ht]

private lemma inv_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 : ℚ) / (b : ℚ) ≤ 1 / (a : ℚ) := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ hbq haq]
  linarith

private lemma nat_le_of_inv_ge {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (h : (1 : ℚ) / (k : ℚ) ≤ 1 / (a : ℚ)) : a ≤ k := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_div_iff₀ hkq haq] at h
  have : (a : ℚ) ≤ (k : ℚ) := by linarith
  exact_mod_cast this

private lemma orb_char_ge_zero_imp (g : ℕ) (ms : List ℕ)
    (hsort : ms.Pairwise (· ≤ ·)) (hge : ∀ m ∈ ms, 2 ≤ m)
    (hχ : 0 ≤ orbifoldEulerChar g ms) :
    IsNonhyperbolicOrbifoldSignature g ms := by
  unfold orbifoldEulerChar at hχ
  have hlen := sum_ge_half_length hge
  have hg_le : (2 : ℚ) * (g : ℚ) + (ms.length : ℚ) / 2 ≤ 2 := by linarith
  have hg_nat : g ≤ 1 := by
    have : (g : ℚ) ≤ 1 := by linarith [show (0 : ℚ) ≤ (ms.length : ℚ) / 2 by positivity]
    exact_mod_cast this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg_nat with rfl | rfl
  · -- g = 0
    match ms with
    | [] =>
      left; exact ⟨rfl, Or.inl rfl⟩
    | [m] =>
      have hm : 2 ≤ m := hge m (by simp)
      right; right; exact ⟨rfl, Or.inl ⟨m, hm, rfl⟩⟩
    | [m1, m2] =>
      have hm1 : 2 ≤ m1 := hge m1 (by simp)
      have h12 : m1 ≤ m2 := (List.pairwise_cons.mp hsort).1 m2 (by simp)
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · left; exact ⟨rfl, Or.inr (Or.inl ⟨m1, hm1, rfl⟩)⟩
      · right; right; exact ⟨rfl, Or.inr ⟨m1, m2, hm1, hlt, rfl⟩⟩
    | [m1, m2, m3] =>
      have hm1 : 2 ≤ m1 := hge m1 (by simp)
      have hm2 : 2 ≤ m2 := hge m2 (by simp)
      have hm3 : 2 ≤ m3 := hge m3 (by simp)
      have h12 : m1 ≤ m2 := (List.pairwise_cons.mp hsort).1 m2 (by simp)
      have h23 : m2 ≤ m3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 m3 (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_zero, mul_zero, sub_zero] at hχ
      have hsum : (1 : ℚ) ≤ 1 / (m1 : ℚ) + 1 / (m2 : ℚ) + 1 / (m3 : ℚ) := by linarith
      have hi12 := inv_le_of_le (by omega : 1 ≤ m1) h12
      have hi13 := inv_le_of_le (by omega : 1 ≤ m1) (le_trans h12 h23)
      have hm1_le3 : m1 ≤ 3 := nat_le_of_inv_ge (by omega) (by omega) (by linarith)
      have hm1_cases : m1 = 2 ∨ m1 = 3 := by omega
      rcases hm1_cases with rfl | rfl
      · -- m1 = 2
        have hsum2 : (1 : ℚ) / 2 ≤ 1 / (m2 : ℚ) + 1 / (m3 : ℚ) := by norm_num at hsum; linarith
        have hi23 := inv_le_of_le (by omega : 1 ≤ m2) h23
        have hm2_le4 : m2 ≤ 4 := nat_le_of_inv_ge (by omega) (by omega) (by linarith)
        have hm2_cases : m2 = 2 ∨ m2 = 3 ∨ m2 = 4 := by omega
        rcases hm2_cases with rfl | rfl | rfl
        · left; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨m3, hm3, rfl⟩))⟩
        · have hm3_le6 : m3 ≤ 6 := nat_le_of_inv_ge (by omega) (by omega) (by norm_num at hsum2; linarith)
          have hm3_cases : m3 = 3 ∨ m3 = 4 ∨ m3 = 5 ∨ m3 = 6 := by omega
          rcases hm3_cases with rfl | rfl | rfl | rfl
          · left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          · left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
          · right; left; exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
        · have hm3_le4 : m3 ≤ 4 := nat_le_of_inv_ge (by omega) (by omega) (by norm_num at hsum2; linarith)
          have hm3_eq : m3 = 4 := by omega
          subst hm3_eq
          right; left; exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · -- m1 = 3
        have hsum3 : (2 : ℚ) / 3 ≤ 1 / (m2 : ℚ) + 1 / (m3 : ℚ) := by norm_num at hsum; linarith
        have hi23 := inv_le_of_le (by omega : 1 ≤ m2) h23
        have hm2_le3 : m2 ≤ 3 := nat_le_of_inv_ge (by omega) (by omega) (by linarith)
        have hm2_eq : m2 = 3 := by omega
        subst hm2_eq
        have hm3_le3 : m3 ≤ 3 := nat_le_of_inv_ge (by omega) (by omega) (by norm_num at hsum3; linarith)
        have hm3_eq : m3 = 3 := by omega
        subst hm3_eq
        right; left; exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    | [m1, m2, m3, m4] =>
      have hm1 : 2 ≤ m1 := hge m1 (by simp)
      have hm2 : 2 ≤ m2 := hge m2 (by simp)
      have hm3 : 2 ≤ m3 := hge m3 (by simp)
      have hm4 : 2 ≤ m4 := hge m4 (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_zero, mul_zero, sub_zero] at hχ
      have hsum : (2 : ℚ) ≤ 1 / (m1 : ℚ) + 1 / (m2 : ℚ) + 1 / (m3 : ℚ) + 1 / (m4 : ℚ) := by linarith
      have hi1 := inv_le_of_le (by omega : 1 ≤ 2) hm1
      have hi2 := inv_le_of_le (by omega : 1 ≤ 2) hm2
      have hi3 := inv_le_of_le (by omega : 1 ≤ 2) hm3
      have hi4 := inv_le_of_le (by omega : 1 ≤ 2) hm4
      have h1 : m1 = 2 := by
        have := nat_le_of_inv_ge (a := m1) (k := 2) (by omega) (by omega) (by linarith)
        omega
      have h2 : m2 = 2 := by
        have := nat_le_of_inv_ge (a := m2) (k := 2) (by omega) (by omega) (by linarith)
        omega
      have h3 : m3 = 2 := by
        have := nat_le_of_inv_ge (a := m3) (k := 2) (by omega) (by omega) (by linarith)
        omega
      have h4 : m4 = 2 := by
        have := nat_le_of_inv_ge (a := m4) (k := 2) (by omega) (by omega) (by linarith)
        omega
      subst h1; subst h2; subst h3; subst h4
      right; left; exact Or.inr ⟨rfl, Or.inl rfl⟩
    | m1 :: m2 :: m3 :: m4 :: m5 :: rest =>
      exfalso
      simp only [List.length_cons, Nat.cast_zero, mul_zero, zero_add] at hg_le
      have : (5 : ℚ) ≤ ((rest.length + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 5 ≤ rest.length + 1 + 1 + 1 + 1 + 1)
      linarith
  · -- g = 1
    have hms_zero : ms.length = 0 := by
      have : (ms.length : ℚ) ≤ 0 := by norm_num at hg_le; linarith
      have : ms.length ≤ 0 := by exact_mod_cast this
      omega
    have hnil : ms = [] := List.eq_nil_of_length_eq_zero hms_zero
    subst hnil
    right; left; exact Or.inl ⟨rfl, rfl⟩

private lemma orb_char_of_good_spherical {g : ℕ} {ms : List ℕ} (h : IsGoodSphericalOrbifold g ms) :
    0 < orbifoldEulerChar g ms := by
  rcases h with ⟨rfl, rfl | ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩ | rfl | rfl | rfl⟩
  · unfold orbifoldEulerChar; norm_num
  · unfold orbifoldEulerChar
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      mul_zero, sub_zero]
    have : (0 : ℚ) < 1 / (m : ℚ) := by positivity
    linarith
  · unfold orbifoldEulerChar
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      mul_zero, sub_zero]
    have : (0 : ℚ) < (n : ℚ)⁻¹ := by positivity
    norm_num; linarith
  · unfold orbifoldEulerChar; norm_num
  · unfold orbifoldEulerChar; norm_num
  · unfold orbifoldEulerChar; norm_num

private lemma orb_char_of_good_euclidean {g : ℕ} {ms : List ℕ} (h : IsGoodEuclideanOrbifold g ms) :
    orbifoldEulerChar g ms = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ <;> (unfold orbifoldEulerChar; norm_num)

private lemma orb_char_of_bad_spherical {g : ℕ} {ms : List ℕ} (h : IsBadSphericalOrbifold g ms) :
    0 < orbifoldEulerChar g ms := by
  rcases h with ⟨rfl, ⟨m, hm, rfl⟩ | ⟨m1, m2, hm1, hm12, rfl⟩⟩
  · unfold orbifoldEulerChar
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      mul_zero, sub_zero]
    have : (0 : ℚ) < 1 / (m : ℚ) := by positivity
    linarith
  · unfold orbifoldEulerChar
    have hm1_pos : (0 : ℚ) < (m1 : ℚ) := by exact_mod_cast (by omega : 0 < m1)
    have hm2_pos : (0 : ℚ) < (m2 : ℚ) := by exact_mod_cast (by omega : 0 < m2)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      mul_zero, sub_zero]
    have h1 : (0 : ℚ) < 1 / (m1 : ℚ) := by positivity
    have h2 : (0 : ℚ) < 1 / (m2 : ℚ) := by positivity
    linarith

theorem orbifold_nonhyperbolic_classification_proof :
    (∀ (g : ℕ) (ms : List ℕ), ms.Pairwise (· ≤ ·) → (∀ m ∈ ms, 2 ≤ m) →
      (0 ≤ orbifoldEulerChar g ms ↔ IsNonhyperbolicOrbifoldSignature g ms) ∧
      (orbifoldEulerChar g ms = 0 ↔ IsGoodEuclideanOrbifold g ms) ∧
      (0 < orbifoldEulerChar g ms ↔
        IsGoodSphericalOrbifold g ms ∨ IsBadSphericalOrbifold g ms) ∧
      ¬ (IsGoodSphericalOrbifold g ms ∧ IsGoodEuclideanOrbifold g ms) ∧
      ¬ (IsGoodSphericalOrbifold g ms ∧ IsBadSphericalOrbifold g ms) ∧
      ¬ (IsGoodEuclideanOrbifold g ms ∧ IsBadSphericalOrbifold g ms)) ∧
    (∀ (m1 m2 : ℕ), 2 ≤ m1 → m1 < m2 →
      let d := Nat.gcd m1 m2
      1 ≤ d ∧ Nat.Coprime (m1 / d) (m2 / d) ∧
      d * (m1 / d) = m1 ∧ d * (m2 / d) = m2 ∧ m1 / d < m2 / d) := by
  constructor
  · intro g ms hsort hge
    have hdisj_se : ¬ (IsGoodSphericalOrbifold g ms ∧ IsGoodEuclideanOrbifold g ms) := by
      rintro ⟨hs, he⟩
      linarith [orb_char_of_good_spherical hs, orb_char_of_good_euclidean he]
    have hdisj_eb : ¬ (IsGoodEuclideanOrbifold g ms ∧ IsBadSphericalOrbifold g ms) := by
      rintro ⟨he, hb⟩
      linarith [orb_char_of_good_euclidean he, orb_char_of_bad_spherical hb]
    have hdisj_sb : ¬ (IsGoodSphericalOrbifold g ms ∧ IsBadSphericalOrbifold g ms) := by
      rintro ⟨⟨_, hs⟩, ⟨_, hb⟩⟩
      rcases hs with rfl | ⟨m, _, rfl⟩ | ⟨n, _, rfl⟩ | rfl | rfl | rfl <;>
        rcases hb with ⟨m', _, hEq⟩ | ⟨m1, m2, _, hlt, hEq⟩ <;>
        cases hEq
      omega
    refine ⟨?_, ?_, ?_, hdisj_se, hdisj_sb, hdisj_eb⟩
    · constructor
      · exact orb_char_ge_zero_imp g ms hsort hge
      · rintro (hs | he | hb)
        · exact le_of_lt (orb_char_of_good_spherical hs)
        · exact le_of_eq (orb_char_of_good_euclidean he).symm
        · exact le_of_lt (orb_char_of_bad_spherical hb)
    · constructor
      · intro h0
        rcases orb_char_ge_zero_imp g ms hsort hge (le_of_eq h0.symm) with hs | he | hb
        · exfalso; linarith [orb_char_of_good_spherical hs]
        · exact he
        · exfalso; linarith [orb_char_of_bad_spherical hb]
      · exact orb_char_of_good_euclidean
    · constructor
      · intro hpos
        rcases orb_char_ge_zero_imp g ms hsort hge (le_of_lt hpos) with hs | he | hb
        · exact Or.inl hs
        · exfalso; linarith [orb_char_of_good_euclidean he]
        · exact Or.inr hb
      · rintro (hs | hb)
        · exact orb_char_of_good_spherical hs
        · exact orb_char_of_bad_spherical hb
  · intro m1 m2 hm1 hm12
    dsimp only []
    set d := Nat.gcd m1 m2
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m2 (by omega)
    have hd1 : d ∣ m1 := Nat.gcd_dvd_left m1 m2
    have hd2 : d ∣ m2 := Nat.gcd_dvd_right m1 m2
    have hmul1 : d * (m1 / d) = m1 := Nat.mul_div_cancel' hd1
    have hmul2 : d * (m2 / d) = m2 := Nat.mul_div_cancel' hd2
    refine ⟨by omega, Nat.coprime_div_gcd_div_gcd hd_pos, hmul1, hmul2, ?_⟩
    by_contra hge
    have hle : m2 / d ≤ m1 / d := Nat.le_of_not_lt hge
    have : d * (m2 / d) ≤ d * (m1 / d) := Nat.mul_le_mul_left d hle
    omega

/-! ### Engine 2: Unified Stein-Fibration Puncture Avoidance & `ℂ²` Jacobian -/

theorem stein_puncture_avoidance_and_jacobian_proof :
    (∀ {U : Type*} (π : U → ℂ) (Φ : ℂ × ℂ → U) (Ftilde : Set U) (D : Set ℂ)
        (c g h : ℂ → ℂ) (z0 w0 : ℂ),
      (∀ z w, π (Φ (z, w)) = z) →
      (∀ x ∈ Ftilde, π x ∈ D) →
      (∀ d ∈ D, Φ (d, c d) ∉ Ftilde) →
      z0 ∉ D → g z0 = w0 → h z0 ≠ 0 →
      (∀ d ∈ D, h d = 0 ∧ g d = c d) →
      (∀ z w, Φ (z, g z + h z * w) ∉ Ftilde) ∧
      Φ (z0, g z0 + h z0 * 0) = Φ (z0, w0)) ∧
    (∀ (Φ : ℂ × ℂ → ℂ × ℂ) (dΦ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
        (g h : ℂ → ℂ) (z0 w0 g' h' : ℂ),
      HasFDerivAt Φ (dΦ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z0, w0) →
      HasDerivAt g g' z0 → HasDerivAt h h' z0 →
      g z0 = w0 → h z0 ≠ 0 →
      ∃ dΨ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
        HasFDerivAt (fun p : ℂ × ℂ => Φ (p.1, g p.1 + h p.1 * p.2))
          (dΨ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z0, 0) ∧
        ∀ u v : ℂ, dΨ (u, v) = dΦ (u, g' * u + h z0 * v)) := by
  constructor
  · intro U π Φ Ftilde D c g h z0 w0 hπ hproj hmiss _hz0 hg0 _hh0 hD
    refine ⟨fun z w hmem => ?_, by rw [mul_zero, add_zero, hg0]⟩
    have hzD : z ∈ D := by
      have := hproj _ hmem
      rwa [hπ] at this
    obtain ⟨hhz, hgz⟩ := hD z hzD
    rw [hhz, zero_mul, add_zero, hgz] at hmem
    exact hmiss z hzD hmem
  · intro Φ dΦ g h z0 w0 g' h' hΦ hg hh hg0 hh0
    let L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
      { toFun := fun p => (p.1, g' * p.1 + h z0 * p.2)
        invFun := fun q => (q.1, (h z0)⁻¹ * (q.2 - g' * q.1))
        map_add' := fun p1 p2 => by
          ext
          · simp
          · simp; ring
        map_smul' := fun a p => by
          ext
          · simp
          · simp; ring
        left_inv := fun p => by
          ext
          · rfl
          · dsimp only []; field_simp [hh0]; ring
        right_inv := fun q => by
          ext
          · rfl
          · dsimp only []; field_simp [hh0]; ring
        continuous_toFun := continuous_fst.prodMk
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_invFun := continuous_fst.prodMk
          (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))) }
    refine ⟨L.trans dΦ, ?_, fun u v => rfl⟩
    have hg_f : HasFDerivAt (fun p : ℂ × ℂ => g p.1)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g').comp
          (ContinuousLinearMap.fst ℂ ℂ ℂ)) (z0, 0) :=
      hg.hasFDerivAt.comp (z0, 0) (hasFDerivAt_fst (𝕜 := ℂ))
    have hh_f : HasFDerivAt (fun p : ℂ × ℂ => h p.1)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h').comp
          (ContinuousLinearMap.fst ℂ ℂ ℂ)) (z0, 0) :=
      hh.hasFDerivAt.comp (z0, 0) (hasFDerivAt_fst (𝕜 := ℂ))
    have hmul_f := hh_f.mul (hasFDerivAt_snd (𝕜 := ℂ) (p := (z0, (0 : ℂ))))
    have hsnd_f := hg_f.add hmul_f
    have hinner := (hasFDerivAt_fst (𝕜 := ℂ) (p := (z0, (0 : ℂ)))).prodMk hsnd_f
    have hL_eq : ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g').comp
            (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
         (h z0 • ContinuousLinearMap.snd ℂ ℂ ℂ +
          (0 : ℂ) • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h').comp
            (ContinuousLinearMap.fst ℂ ℂ ℂ))))) = (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      ext <;> simp [L, mul_comm]
    rw [hL_eq] at hinner
    have hval : ((z0, (0 : ℂ)).1, g (z0, (0 : ℂ)).1 + h (z0, (0 : ℂ)).1 * (z0, (0 : ℂ)).2) = (z0, w0) := by
      simp [hg0]
    rw [← hval] at hΦ
    exact hΦ.comp (z0, 0) hinner

/-! ### Engine 3: Orbifold Base-Change Branch Factorization and Fiber Adjunction -/

private lemma root_of_unity_pow_eq_one (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) ^ m = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← pow_mul, ← Complex.exp_nat_mul]
  have harg : ((j * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hm0]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma root_of_unity_inj (m : ℕ) (hm : 1 ≤ m) {j1 j2 : ℕ} (h1 : j1 < m) (h2 : j2 < m)
    (heq : Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j1 =
           Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j2) : j1 = j2 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk' : ((j1 : ℂ) - (j2 : ℂ)) * (2 * Real.pi * Complex.I) =
      ((k : ℂ) * (m : ℂ)) * (2 * Real.pi * Complex.I) := by
    have := congr_arg (fun z : ℂ => z * (m : ℂ)) hk
    have hl : (j1 : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) =
        (j1 : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm0]
    have hr : ((j2 : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I)) * (m : ℂ) =
        (j2 : ℂ) * (2 * Real.pi * Complex.I) + (k : ℂ) * (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hm0]
    rw [hl, hr] at this
    linear_combination this
  have hsub : (j1 : ℂ) - (j2 : ℂ) = (k : ℂ) * (m : ℂ) := mul_right_cancel₀ h2piI hk'
  have hsub_int : (j1 : ℤ) - (j2 : ℤ) = k * (m : ℤ) := by exact_mod_cast hsub
  have hk_zero : k = 0 := by nlinarith
  subst hk_zero
  omega

private lemma pow_sub_one_eq_prod_roots (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    z ^ m - 1 = ∏ j ∈ Finset.range m, (z - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  let P : Polynomial ℂ := Polynomial.X ^ m - 1
  let Q : Polynomial ℂ := ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ j))
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hQ_dvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro j1 hj1 j2 hj2 hne
      have hne_val : ζ ^ j1 ≠ ζ ^ j2 := fun h =>
        hne (root_of_unity_inj m hm (Finset.mem_range.mp hj1) (Finset.mem_range.mp hj2) h)
      exact Polynomial.pairwise_coprime_X_sub_C (fun a b h => h) hne_val
    · intro j _
      rw [Polynomial.dvd_iff_isRoot]
      simp [P, ζ, root_of_unity_pow_eq_one m hm j]
  have hPQ : Q = P := by
    obtain ⟨R, hR⟩ := hQ_dvd
    have hR_ne : R ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hR
      exact hP_monic.ne_zero hR
    have hR_deg : R.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hR
      rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hP_deg, hQ_deg] at this
      omega
    have hR_monic : R.Monic := by
      have := congr_arg Polynomial.leadingCoeff hR
      rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at this
      exact this.symm
    have hR_one : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
    rw [hR_one, mul_one] at hR
    exact hR.symm
  have heval := congr_arg (fun p : Polynomial ℂ => p.eval z) hPQ
  simpa [P, Q, Polynomial.eval_prod] using heval.symm

private lemma pow_sub_pow_eq_prod_roots (m : ℕ) (hm : 1 ≤ m) (w c : ℂ) :
    w ^ m - c ^ m = ∏ j ∈ Finset.range m, (w - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * c) := by
  by_cases hc : c = 0
  · subst hc
    simp [zero_pow (by omega : m ≠ 0)]
  · have hcm : c ^ m ≠ 0 := pow_ne_zero m hc
    have h1 := pow_sub_one_eq_prod_roots m hm (w / c)
    have h2 := congr_arg (fun x : ℂ => x * c ^ m) h1
    have hlhs : ((w / c) ^ m - 1) * c ^ m = w ^ m - c ^ m := by
      rw [div_pow]; field_simp [hcm]
    have hrhs : (∏ j ∈ Finset.range m, (w / c - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j)) * c ^ m =
        ∏ j ∈ Finset.range m, (w - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * c) := by
      have hcm_prod : c ^ m = ∏ _j ∈ Finset.range m, c := by simp
      rw [hcm_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      field_simp [hc]
    rw [hlhs, hrhs] at h2
    exact h2

theorem orbifold_base_change_factorization_and_adjunction_proof :
    (∀ (m : ℕ), 1 ≤ m → ∀ (w v g : ℂ),
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
      w ^ m - v ^ m * g ^ m = ∏ j ∈ Finset.range m, (w - ζ ^ j * v * g) ∧
      (v * g ≠ 0 → ∀ j1 < m, ∀ j2 < m,
        ζ ^ j1 * v * g = ζ ^ j2 * v * g → j1 = j2)) ∧
    (∀ (d k : ℕ), 1 ≤ d → ∀ (w v g : ℂ),
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
      w ^ d - v ^ d * g ^ (d * k) = ∏ j ∈ Finset.range d, (w - ζ ^ j * v * g ^ k)) ∧
    (∀ (KS_dot_pE KS'_dot_E E_sq : ℤ),
      KS_dot_pE = 0 → KS'_dot_E = KS_dot_pE →
      (2 * (0 : ℤ) - 2 = KS'_dot_E + E_sq) → E_sq = -2 ∧ E_sq ≠ -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm w v g
    dsimp only []
    constructor
    · have h := pow_sub_pow_eq_prod_roots m hm w (v * g)
      rw [mul_pow] at h
      refine h.trans (Finset.prod_congr rfl fun j _ => by ring)
    · intro hvg j1 h1 j2 h2 heq
      have heq' : Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j1 * (v * g) =
          Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j2 * (v * g) := by
        linear_combination heq
      exact root_of_unity_inj m hm h1 h2 (mul_right_cancel₀ hvg heq')
  · intro d k hd w v g
    dsimp only []
    have h := pow_sub_pow_eq_prod_roots d hd w (v * g ^ k)
    rw [mul_pow, ← pow_mul, mul_comm k d] at h
    refine h.trans (Finset.prod_congr rfl fun j _ => by ring)
  · intro a b c ha hb hadj
    omega

end OkaSurfaces
