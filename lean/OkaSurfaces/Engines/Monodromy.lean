/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `SL₂(ℤ)` Monodromy, Dehn-Twist Obstruction, and Virtual Abelianness (Appendix A.2)

Pure-Mathlib proofs of:
- `sl2z_stabilizer_abelian_and_dehn_obstruction_proof` (Appendix A.2 Part 1)
- `elliptic_monodromy_virtually_abelian_proof` (Appendix A.2 Part 2)
-/

@[expose] public section

namespace OkaSurfaces

open scoped BigOperators Matrix

/-! ### Part 1: `SL₂(ℤ)` Transvections, Stabilizer Commutativity, and Dehn Obstruction -/

private lemma transvection2_det (v : ℤ × ℤ) (b : ℤ) :
    (transvection2 v b).det = 1 := by
  simp only [transvection2, Matrix.det_fin_two_of]
  ring

private lemma transvection2_neg (v : ℤ × ℤ) (b : ℤ) :
    transvection2 (-v) b = transvection2 v b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection2]

private lemma transvection2_mul (v : ℤ × ℤ) (b1 b2 : ℤ) :
    transvection2 v b1 * transvection2 v b2 = transvection2 v (b1 + b2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma transvection2_zero (v : ℤ × ℤ) :
    transvection2 v 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection2]

private lemma primitive_sl2z_completion (v0 : ℤ × ℤ) (hprim : IsPrimitive2 v0) :
    ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℤ, P.1.mulVec ![1, 0] = ![v0.1, v0.2] := by
  have hbez : (Int.gcd v0.1 v0.2 : ℤ) = v0.1 * Int.gcdA v0.1 v0.2 + v0.2 * Int.gcdB v0.1 v0.2 :=
    Int.gcd_eq_gcd_ab v0.1 v0.2
  rw [hprim] at hbez
  set a := Int.gcdA v0.1 v0.2
  set b := Int.gcdB v0.1 v0.2
  refine ⟨⟨!![v0.1, -b; v0.2, a], ?_⟩, ?_⟩
  · simp only [Matrix.det_fin_two_of]
    simp only [Nat.cast_one] at hbez
    linarith
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma stabilizes_e1_entries (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hstab : StabilizesLine2 M (1, 0)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M.1 0 0 = s ∧ M.1 1 0 = 0 ∧ M.1 1 1 = s := by
  rcases hstab with ⟨s, hs, hmul⟩
  have h0 : M.1 0 0 = s := by
    have := congrFun hmul 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : M.1 1 0 = 0 := by
    have := congrFun hmul 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have hM := M.2
    rw [Matrix.det_fin_two] at hM
    exact hM
  rw [h0, h1, mul_zero, sub_zero] at hdet
  have h11 : M.1 1 1 = s := by
    rcases hs with rfl | rfl <;> linarith
  exact ⟨s, hs, h0, h1, h11⟩

private lemma stabilizes_e1_commute (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : StabilizesLine2 A (1, 0)) (hB : StabilizesLine2 B (1, 0)) :
    A * B = B * A := by
  rcases stabilizes_e1_entries A hA with ⟨sA, _, hA00, hA10, hA11⟩
  rcases stabilizes_e1_entries B hB with ⟨sB, _, hB00, hB10, hB11⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA10, hA11, hB00, hB10, hB11] <;> ring

private lemma stabilizes_conj_e1 (A P : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v0 : ℤ × ℤ)
    (hP : P.1.mulVec ![1, 0] = ![v0.1, v0.2]) (hA : StabilizesLine2 A v0) :
    StabilizesLine2 (P⁻¹ * A * P) (1, 0) := by
  rcases hA with ⟨s, hs, hmul⟩
  refine ⟨s, hs, ?_⟩
  let M1 : Matrix (Fin 2) (Fin 2) ℤ := P⁻¹.1
  let M2 : Matrix (Fin 2) (Fin 2) ℤ := A.1
  let M3 : Matrix (Fin 2) (Fin 2) ℤ := P.1
  have hinv : M1 * M3 = 1 := by
    change (P⁻¹ * P).1 = 1
    rw [inv_mul_cancel]
    rfl
  have hcoe : (P⁻¹ * A * P).1 = M1 * M2 * M3 := rfl
  change (P⁻¹ * A * P).1.mulVec ![1, 0] = s • ![1, 0]
  rw [hcoe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change M1.mulVec (M2.mulVec (P.1.mulVec ![1, 0])) = s • ![1, 0]
  rw [hP]
  change M1.mulVec (A.1.mulVec ![v0.1, v0.2]) = s • ![1, 0]
  rw [hmul, Matrix.mulVec_smul, ← hP]
  change s • M1.mulVec (M3.mulVec ![1, 0]) = s • ![1, 0]
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

private lemma transvection2_list_prod (v0 : ℤ × ℤ) :
    ∀ (pairs : List (ℕ × ℤ)),
      (∀ p ∈ pairs, p.2 = 1 ∨ p.2 = -1) →
      (pairs.map (fun p => transvection2 (p.2 • v0) (p.1 : ℤ))).prod =
        transvection2 v0 (pairs.map (fun p => (p.1 : ℤ))).sum
  | [], _ => by
      simp [transvection2_zero]
  | p :: ps, hp => by
      have hp0 : p.2 = 1 ∨ p.2 = -1 := hp p (List.mem_cons_self)
      have hps : ∀ q ∈ ps, q.2 = 1 ∨ q.2 = -1 := fun q hq => hp q (List.mem_cons_of_mem p hq)
      have hstep : transvection2 (p.2 • v0) (p.1 : ℤ) = transvection2 v0 (p.1 : ℤ) := by
        rcases hp0 with h1 | hneg
        · rw [h1, one_zsmul]
        · rw [hneg, neg_one_zsmul, transvection2_neg]
      simp only [List.map_cons, List.prod_cons, List.sum_cons, hstep,
        transvection2_list_prod v0 ps hps, transvection2_mul]

private lemma list_nat_sum_pos :
    ∀ (pairs : List (ℕ × ℤ)), pairs ≠ [] → (∀ p ∈ pairs, 1 ≤ p.1) →
      0 < (pairs.map (fun p => (p.1 : ℤ))).sum
  | [], hne, _ => (hne rfl).elim
  | p :: ps, _, hp => by
      have hp0 : (1 : ℤ) ≤ (p.1 : ℤ) := by
        exact_mod_cast hp p List.mem_cons_self
      have hps_nonneg : 0 ≤ (ps.map (fun q => (q.1 : ℤ))).sum := by
        apply List.sum_nonneg
        intro z hz
        rcases List.mem_map.mp hz with ⟨q, _, rfl⟩
        exact Nat.cast_nonneg q.1
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Proof of `sl2z_stabilizer_abelian_and_dehn_obstruction` (Appendix A.2 Part 1). -/
theorem sl2z_stabilizer_abelian_and_dehn_obstruction_proof :
    (∀ (v : ℤ × ℤ) (b b1 b2 : ℤ),
      (transvection2 v b).det = 1 ∧
      transvection2 (-v) b = transvection2 v b ∧
      transvection2 v b1 * transvection2 v b2 = transvection2 v (b1 + b2)) ∧
    (∀ v0 : ℤ × ℤ, IsPrimitive2 v0 →
      ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℤ, P.1.mulVec ![1, 0] = ![v0.1, v0.2]) ∧
    (∀ (v0 : ℤ × ℤ), IsPrimitive2 v0 →
      ∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        StabilizesLine2 A v0 → StabilizesLine2 B v0 →
        A * B = B * A ∧
        ∀ (pairs : List (ℕ × ℤ)), pairs ≠ [] →
          (∀ p ∈ pairs, 1 ≤ p.1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
          (pairs.map (fun p => transvection2 (p.2 • v0) (p.1 : ℤ))).prod ≠
            ((A * B * A⁻¹ * B⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) := by
  refine ⟨?_, primitive_sl2z_completion, ?_⟩
  · intro v b b1 b2
    exact ⟨transvection2_det v b, transvection2_neg v b, transvection2_mul v b1 b2⟩
  · intro v0 hprim A B hA hB
    rcases primitive_sl2z_completion v0 hprim with ⟨P, hP⟩
    have hA' : StabilizesLine2 (P⁻¹ * A * P) (1, 0) := stabilizes_conj_e1 A P v0 hP hA
    have hB' : StabilizesLine2 (P⁻¹ * B * P) (1, 0) := stabilizes_conj_e1 B P v0 hP hB
    have hcomm' : (P⁻¹ * A * P) * (P⁻¹ * B * P) = (P⁻¹ * B * P) * (P⁻¹ * A * P) :=
      stabilizes_e1_commute _ _ hA' hB'
    have hcomm : A * B = B * A := by
      have h1 : P⁻¹ * (A * B) * P = P⁻¹ * (B * A) * P := by
        simpa [mul_assoc] using hcomm'
      have h2 := congrArg (fun M => P * M * P⁻¹) h1
      simpa [mul_assoc] using h2
    refine ⟨hcomm, ?_⟩
    intro pairs hne hpairs
    have hcomm_one : ((A * B * A⁻¹ * B⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) = 1 := by
      have hc : A * B * A⁻¹ * B⁻¹ = 1 := by
        rw [hcomm]
        group
      rw [hc, inv_one]
    rw [hcomm_one]
    have hprod := transvection2_list_prod v0 pairs (fun p hp => (hpairs p hp).2)
    rw [hprod]
    set S : ℤ := (pairs.map (fun p => (p.1 : ℤ))).sum
    have hS : 0 < S := list_nat_sum_pos pairs hne (fun p hp => (hpairs p hp).1)
    intro hEq
    have h01 : -(S * v0.1 * v0.1) = 0 := by
      have := congrFun (congrFun hEq 0) 1
      simpa [transvection2] using this
    have h10 : S * v0.2 * v0.2 = 0 := by
      have := congrFun (congrFun hEq 1) 0
      simpa [transvection2] using this
    have hv1 : v0.1 = 0 := by
      have hmul0 : S * (v0.1 * v0.1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hSz | hsq
      · linarith
      · exact mul_self_eq_zero.mp hsq
    have hv2 : v0.2 = 0 := by
      have hmul0 : S * (v0.2 * v0.2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hSz | hsq
      · linarith
      · exact mul_self_eq_zero.mp hsq
    have hgcd : Int.gcd v0.1 v0.2 = 0 := by
      rw [hv1, hv2]
      rfl
    rw [hprim] at hgcd
    exact Nat.one_ne_zero hgcd

/-! ### Part 2: Group-Theoretic Monodromy Engine for Virtual Abelianness -/

private lemma coprime_spindle_trivial {G : Type*} [Group G] (a b : G) (m1 m2 : ℕ)
    (hcop : Nat.Coprime m1 m2) (ha : a ^ m1 = 1) (hb : b ^ m2 = 1) (hab : a * b = 1) :
    a = 1 ∧ b = 1 := by
  have hb_eq : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have ha2 : a ^ m2 = 1 := by
    have h1 : (a⁻¹) ^ m2 = 1 := hb_eq ▸ hb
    rw [inv_pow, inv_eq_one] at h1
    exact h1
  have ha1z : a ^ (m1 : ℤ) = 1 := by
    rw [zpow_natCast]
    exact ha
  have ha2z : a ^ (m2 : ℤ) = 1 := by
    rw [zpow_natCast]
    exact ha2
  have hbez : (Nat.gcd m1 m2 : ℤ) =
      (m1 : ℤ) * Int.gcdA (m1 : ℤ) (m2 : ℤ) + (m2 : ℤ) * Int.gcdB (m1 : ℤ) (m2 : ℤ) := by
    simpa [Int.gcd_natCast_natCast] using Int.gcd_eq_gcd_ab (m1 : ℤ) (m2 : ℤ)
  rw [hcop.gcd_eq_one] at hbez
  have ha_one : a = 1 := by
    calc a = a ^ (1 : ℤ) := (zpow_one a).symm
      _ = a ^ ((m1 : ℤ) * Int.gcdA (m1 : ℤ) (m2 : ℤ) +
            (m2 : ℤ) * Int.gcdB (m1 : ℤ) (m2 : ℤ)) := by rw [← hbez]; norm_cast
      _ = (a ^ (m1 : ℤ)) ^ Int.gcdA (m1 : ℤ) (m2 : ℤ) *
            (a ^ (m2 : ℤ)) ^ Int.gcdB (m1 : ℤ) (m2 : ℤ) := by
            rw [zpow_add, zpow_mul, zpow_mul]
      _ = 1 := by rw [ha1z, ha2z, one_zpow, one_zpow, one_mul]
  refine ⟨ha_one, ?_⟩
  rw [hb_eq, ha_one, inv_one]

private lemma noncollinear_finite_quotient (H : AddSubgroup (ℤ × ℤ)) (v1 v2 : ℤ × ℤ)
    (hv1 : v1 ∈ H) (hv2 : v2 ∈ H) (hsymp : sympForm2 v1 v2 ≠ 0) :
    Finite ((ℤ × ℤ) ⧸ H) := by
  set D : ℤ := sympForm2 v1 v2
  have hD_ne : D ≠ 0 := hsymp
  have hD0 : (D, (0 : ℤ)) ∈ H := by
    have hmem : v2.2 • v1 - v1.2 • v2 ∈ H := H.sub_mem (H.zsmul_mem hv1 _) (H.zsmul_mem hv2 _)
    have heq : v2.2 • v1 - v1.2 • v2 = (D, 0) := by
      ext <;> simp [D, sympForm2] <;> ring
    rwa [heq] at hmem
  have h0D : ((0 : ℤ), D) ∈ H := by
    have hmem : (-v2.1) • v1 + v1.1 • v2 ∈ H := H.add_mem (H.zsmul_mem hv1 _) (H.zsmul_mem hv2 _)
    have heq : (-v2.1) • v1 + v1.1 • v2 = (0, D) := by
      ext <;> simp [D, sympForm2] <;> ring
    rwa [heq] at hmem
  set n : ℕ := D.natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr hD_ne
  have hn_zpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
  have hn0 : ((n : ℤ), (0 : ℤ)) ∈ H := by
    rcases Int.natAbs_eq D with hpos | hneg
    · have : (n : ℤ) = D := hpos.symm
      rwa [this]
    · have : (n : ℤ) = -D := by linarith
      rw [this]
      simpa using H.neg_mem hD0
  have h0n : ((0 : ℤ), (n : ℤ)) ∈ H := by
    rcases Int.natAbs_eq D with hpos | hneg
    · have : (n : ℤ) = D := hpos.symm
      rwa [this]
    · have : (n : ℤ) = -D := by linarith
      rw [this]
      simpa using H.neg_mem h0D
  let f : Fin n × Fin n → (ℤ × ℤ) ⧸ H :=
    fun p => QuotientAddGroup.mk ((p.1.1 : ℤ), (p.2.1 : ℤ))
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      have hx_nonneg : 0 ≤ x.1 % (n : ℤ) := Int.emod_nonneg x.1 (ne_of_gt hn_zpos)
      have hx_lt : x.1 % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x.1 hn_zpos
      have hy_nonneg : 0 ≤ x.2 % (n : ℤ) := Int.emod_nonneg x.2 (ne_of_gt hn_zpos)
      have hy_lt : x.2 % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x.2 hn_zpos
      let rx : Fin n := ⟨(x.1 % (n : ℤ)).toNat, by omega⟩
      let ry : Fin n := ⟨(x.2 % (n : ℤ)).toNat, by omega⟩
      refine ⟨(rx, ry), ?_⟩
      change QuotientAddGroup.mk ((rx.1 : ℤ), (ry.1 : ℤ)) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      have hrx : (rx.1 : ℤ) = x.1 % (n : ℤ) := Int.toNat_of_nonneg hx_nonneg
      have hry : (ry.1 : ℤ) = x.2 % (n : ℤ) := Int.toNat_of_nonneg hy_nonneg
      have hdiff : -((rx.1 : ℤ), (ry.1 : ℤ)) + x =
          (x.1 / (n : ℤ)) • ((n : ℤ), (0 : ℤ)) + (x.2 / (n : ℤ)) • ((0 : ℤ), (n : ℤ)) := by
        ext
        · simp only [Prod.fst_add, Prod.fst_neg, hrx, Prod.smul_fst, smul_eq_mul, mul_zero,
            add_zero]
          have := Int.mul_ediv_add_emod x.1 (n : ℤ)
          linarith
        · simp only [Prod.snd_add, Prod.snd_neg, hry, Prod.smul_snd, smul_eq_mul, mul_zero,
            zero_add]
          have := Int.mul_ediv_add_emod x.2 (n : ℤ)
          linarith
      rw [hdiff]
      exact H.add_mem (H.zsmul_mem hn0 _) (H.zsmul_mem h0n _)
  exact Finite.of_surjective f hf_surj

private lemma central_comm_pow_left {G : Type*} [Group G] (x y c : G)
    (hxy : x * y = c * y * x) (hcx : Commute c x) :
    ∀ n : ℕ, x ^ n * y = c ^ n * y * x ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := central_comm_pow_left x y c hxy hcx n
      calc x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
        _ = x ^ n * (c * y * x) := by rw [hxy]
        _ = (x ^ n * c) * y * x := by simp [mul_assoc]
        _ = (c * x ^ n) * y * x := by rw [(hcx.symm.pow_left n).eq]
        _ = c * (x ^ n * y) * x := by simp [mul_assoc]
        _ = c * (c ^ n * y * x ^ n) * x := by rw [ih]
        _ = c ^ (n + 1) * y * x ^ (n + 1) := by rw [pow_succ', pow_succ]; simp [mul_assoc]

private lemma central_comm_pow_both {G : Type*} [Group G] (x y c : G)
    (hxy : x * y = c * y * x) (hcx : Commute c x) (hcy : Commute c y) (n : ℕ) :
    ∀ r : ℕ, x ^ n * y ^ r = c ^ (n * r) * y ^ r * x ^ n
  | 0 => by simp
  | r + 1 => by
      have ih := central_comm_pow_both x y c hxy hcx hcy n r
      have h1 := central_comm_pow_left x y c hxy hcx n
      calc x ^ n * y ^ (r + 1) = (x ^ n * y ^ r) * y := by rw [pow_succ, mul_assoc]
        _ = (c ^ (n * r) * y ^ r * x ^ n) * y := by rw [ih]
        _ = c ^ (n * r) * y ^ r * (x ^ n * y) := by simp [mul_assoc]
        _ = c ^ (n * r) * y ^ r * (c ^ n * y * x ^ n) := by rw [h1]
        _ = c ^ (n * r) * (y ^ r * c ^ n) * y * x ^ n := by simp [mul_assoc]
        _ = c ^ (n * r) * (c ^ n * y ^ r) * y * x ^ n := by
              rw [((hcy.pow_left n).pow_right r).symm.eq]
        _ = (c ^ (n * r) * c ^ n) * (y ^ r * y) * x ^ n := by simp [mul_assoc]
        _ = c ^ (n * (r + 1)) * y ^ (r + 1) * x ^ n := by
              rw [← pow_add, ← pow_succ, Nat.mul_succ]

private lemma finite_abelian_by_z2_virtually_abelian {G : Type*} [Group G]
    (φ : G →* Multiplicative (ℤ × ℤ)) (hsurj : Function.Surjective φ)
    (hker_fin : Finite φ.ker) (hker_ab : ∀ x ∈ φ.ker, ∀ y ∈ φ.ker, x * y = y * x) :
    IsVirtuallyAbelian G := by
  have : Finite φ.ker := hker_fin
  let : Fintype φ.ker := Fintype.ofFinite φ.ker
  have hconj_mem : ∀ (g : G) (u : φ.ker), g * u.1 * g⁻¹ ∈ φ.ker := by
    intro g u
    change φ (g * u.1 * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show φ u.1 = 1 from u.2, mul_one, mul_inv_cancel]
  let conjAut : G → MulAut φ.ker := fun g =>
    { toFun := fun u => ⟨g * u.1 * g⁻¹, hconj_mem g u⟩
      invFun := fun u => ⟨g⁻¹ * u.1 * g, by
        simpa [inv_inv] using hconj_mem g⁻¹ u⟩
      left_inv := fun u => Subtype.ext (by group)
      right_inv := fun u => Subtype.ext (by group)
      map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let conjAct : G →* MulAut φ.ker :=
    { toFun := conjAut
      map_one' := by
        ext u
        simp [conjAut]
      map_mul' := fun g1 g2 => by
        ext u
        change g1 * g2 * u.1 * (g1 * g2)⁻¹ = g1 * (g2 * u.1 * g2⁻¹) * g1⁻¹
        group }
  have hAut_fin : Finite (MulAut φ.ker) :=
    Finite.of_injective (fun f : MulAut φ.ker => (f : Equiv.Perm φ.ker))
      (fun f1 f2 h => by
        ext x
        exact congrArg (fun e : Equiv.Perm φ.ker => (e x).1) h)
  let : Fintype (MulAut φ.ker) := Fintype.ofFinite (MulAut φ.ker)
  set k : ℕ := Fintype.card (MulAut φ.ker)
  set m : ℕ := Fintype.card φ.ker
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨1⟩
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨1⟩
  set N : ℕ := k * m
  have hN_pos : 0 < N := Nat.mul_pos hk_pos hm_pos
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  rcases hsurj (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) with ⟨e1, he1⟩
  rcases hsurj (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) with ⟨e2, he2⟩
  set x : G := e1 ^ k
  set y : G := e2 ^ k
  have hx_cent : ∀ u ∈ φ.ker, Commute x u := by
    intro u hu
    have h1 : conjAct x = 1 := by
      change conjAct (e1 ^ k) = 1
      rw [map_pow]
      exact pow_card_eq_one (x := conjAct e1)
    have h2 : (conjAct x ⟨u, hu⟩).1 = u := by
      rw [h1]
      rfl
    change x * u = u * x
    have h3 : x * u * x⁻¹ = u := h2
    calc x * u = (x * u * x⁻¹) * x := by group
      _ = u * x := by rw [h3]
  have hy_cent : ∀ u ∈ φ.ker, Commute y u := by
    intro u hu
    have h1 : conjAct y = 1 := by
      change conjAct (e2 ^ k) = 1
      rw [map_pow]
      exact pow_card_eq_one (x := conjAct e2)
    have h2 : (conjAct y ⟨u, hu⟩).1 = u := by
      rw [h1]
      rfl
    change y * u = u * y
    have h3 : y * u * y⁻¹ = u := h2
    calc y * u = (y * u * y⁻¹) * y := by group
      _ = u * y := by rw [h3]
  set c : G := x * y * x⁻¹ * y⁻¹
  have hc_mem : c ∈ φ.ker := by
    change φ (x * y * x⁻¹ * y⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (φ x) (φ y), mul_assoc (φ y) (φ x) (φ x)⁻¹, mul_inv_cancel, mul_one,
      mul_inv_cancel]
  have hcx : Commute c x := (hx_cent c hc_mem).symm
  have hcy : Commute c y := (hy_cent c hc_mem).symm
  have hc_pow : c ^ m = 1 := by
    have hsub : (⟨c, hc_mem⟩ : φ.ker) ^ m = 1 := pow_card_eq_one
    exact congrArg Subtype.val hsub
  have hxy_rel : x * y = c * y * x := by
    simp only [c]
    group
  set x0 : G := x ^ m
  set y0 : G := y ^ m
  have hx0y0 : Commute x0 y0 := by
    change x ^ m * y ^ m = y ^ m * x ^ m
    rw [central_comm_pow_both x y c hxy_rel hcx hcy m m, pow_mul, hc_pow, one_pow, one_mul]
  have hx0_cent : ∀ u ∈ φ.ker, Commute x0 u := fun u hu => (hx_cent u hu).pow_left m
  have hy0_cent : ∀ u ∈ φ.ker, Commute y0 u := fun u hu => (hy_cent u hu).pow_left m
  have hφ_x0 : φ x0 = Multiplicative.ofAdd ((N : ℤ), (0 : ℤ)) := by
    change φ ((e1 ^ k) ^ m) = _
    rw [← pow_mul, map_pow, he1, ← ofAdd_nsmul]
    simp [N]
  have hφ_y0 : φ y0 = Multiplicative.ofAdd ((0 : ℤ), (N : ℤ)) := by
    change φ ((e2 ^ k) ^ m) = _
    rw [← pow_mul, map_pow, he2, ← ofAdd_nsmul]
    simp [N]
  let modN : Multiplicative (ℤ × ℤ) →* Multiplicative (ZMod N × ZMod N) :=
    { toFun := fun p =>
        Multiplicative.ofAdd (((Multiplicative.toAdd p).1 : ZMod N),
          ((Multiplicative.toAdd p).2 : ZMod N))
      map_one' := by
        change Multiplicative.ofAdd (((0 : ℤ) : ZMod N), ((0 : ℤ) : ZMod N)) =
          Multiplicative.ofAdd (0, 0)
        simp
      map_mul' := fun p q => by
        change Multiplicative.ofAdd
            ((((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1 : ℤ) : ZMod N),
             (((Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2 : ℤ) : ZMod N)) =
          Multiplicative.ofAdd
            (((Multiplicative.toAdd p).1 : ZMod N) + ((Multiplicative.toAdd q).1 : ZMod N),
             ((Multiplicative.toAdd p).2 : ZMod N) + ((Multiplicative.toAdd q).2 : ZMod N))
        simp }
  let H : Subgroup G := (modN.comp φ).ker
  have hH_fin : H.FiniteIndex := Subgroup.finiteIndex_ker (modN.comp φ)
  have hH_decomp : ∀ g ∈ H, ∃ u ∈ φ.ker, ∃ a b : ℤ, g = u * (x0 ^ a * y0 ^ b) := by
    intro g hg
    have h0 : modN (φ g) = 1 := hg
    have hpair : (((Multiplicative.toAdd (φ g)).1 : ZMod N),
        ((Multiplicative.toAdd (φ g)).2 : ZMod N)) = (0, 0) :=
      Multiplicative.ofAdd.injective h0
    have hdvd1 : (N : ℤ) ∣ (Multiplicative.toAdd (φ g)).1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (congrArg Prod.fst hpair)
    have hdvd2 : (N : ℤ) ∣ (Multiplicative.toAdd (φ g)).2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (congrArg Prod.snd hpair)
    rcases hdvd1 with ⟨a, ha⟩
    rcases hdvd2 with ⟨b, hb⟩
    refine ⟨g * (x0 ^ a * y0 ^ b)⁻¹, ?_, a, b, by group⟩
    change φ (g * (x0 ^ a * y0 ^ b)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_zpow, map_zpow, hφ_x0, hφ_y0]
    have hprod :
        Multiplicative.ofAdd ((N : ℤ), (0 : ℤ)) ^ a *
          Multiplicative.ofAdd ((0 : ℤ), (N : ℤ)) ^ b = φ g := by
      apply Multiplicative.toAdd.injective
      ext
      · simp [ha, mul_comm]
      · simp [hb, mul_comm]
    rw [hprod, mul_inv_cancel]
  refine ⟨H, hH_fin, ?_⟩
  intro g1 hg1 g2 hg2
  rcases hH_decomp g1 hg1 with ⟨u1, hu1, a1, b1, rfl⟩
  rcases hH_decomp g2 hg2 with ⟨u2, hu2, a2, b2, rfl⟩
  have h_u1_u2 : Commute u1 u2 := hker_ab u1 hu1 u2 hu2
  have h_u1_x2 : Commute u1 (x0 ^ a2) := (hx0_cent u1 hu1).symm.zpow_right a2
  have h_u1_y2 : Commute u1 (y0 ^ b2) := (hy0_cent u1 hu1).symm.zpow_right b2
  have h_x1_u2 : Commute (x0 ^ a1) u2 := (hx0_cent u2 hu2).zpow_left a1
  have h_y1_u2 : Commute (y0 ^ b1) u2 := (hy0_cent u2 hu2).zpow_left b1
  have h_x1_x2 : Commute (x0 ^ a1) (x0 ^ a2) := (Commute.refl x0).zpow_left a1 |>.zpow_right a2
  have h_x1_y2 : Commute (x0 ^ a1) (y0 ^ b2) := (hx0y0.zpow_left a1).zpow_right b2
  have h_y1_x2 : Commute (y0 ^ b1) (x0 ^ a2) := (hx0y0.symm.zpow_left b1).zpow_right a2
  have h_y1_y2 : Commute (y0 ^ b1) (y0 ^ b2) := (Commute.refl y0).zpow_left b1 |>.zpow_right b2
  exact (h_u1_u2.mul_right (h_u1_x2.mul_right h_u1_y2)).mul_left
    ((h_x1_u2.mul_right (h_x1_x2.mul_right h_x1_y2)).mul_left
      (h_y1_u2.mul_right (h_y1_x2.mul_right h_y1_y2)))

private def sl2Upper : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private def sl2Lower : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩

private lemma sl2Upper_pow (n : ℕ) :
    (sl2Upper ^ n).1 = !![(1 : ℤ), (n : ℤ); 0, 1] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ]
      change (sl2Upper ^ n).1 * sl2Upper.1 = _
      rw [ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma sl2Lower_pow (n : ℕ) :
    (sl2Lower ^ n).1 = !![(1 : ℤ), 0; (n : ℤ), 1] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ]
      change (sl2Lower ^ n).1 * sl2Lower.1 = _
      rw [ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]

private lemma freeGroup_fin2_not_virtually_abelian :
    ¬ IsVirtuallyAbelian (FreeGroup (Fin 2)) := by
  rintro ⟨L, hL_fin, hL_ab⟩
  have : L.FiniteIndex := hL_fin
  have : Finite (FreeGroup (Fin 2) ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  have pow_in_L : ∀ g : FreeGroup (Fin 2), ∃ p : ℕ, 1 ≤ p ∧ g ^ p ∈ L := by
    intro g
    rcases Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => (QuotientGroup.mk (g ^ n) : FreeGroup (Fin 2) ⧸ L)) with
      ⟨i, j, hne, heq⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
    refine ⟨j - i, by omega, ?_⟩
    have hquot : (g ^ i)⁻¹ * g ^ j ∈ L := QuotientGroup.eq.mp heq
    have hpow : (g ^ i)⁻¹ * g ^ j = g ^ (j - i) := by
      have hj : j = i + (j - i) := by omega
      conv_lhs => rw [hj, pow_add]
      group
    rwa [← hpow]
  rcases pow_in_L (FreeGroup.of 0) with ⟨p, hp, hpL⟩
  rcases pow_in_L (FreeGroup.of 1) with ⟨q, hq, hqL⟩
  have hcomm : FreeGroup.of (0 : Fin 2) ^ p * FreeGroup.of (1 : Fin 2) ^ q =
      FreeGroup.of (1 : Fin 2) ^ q * FreeGroup.of (0 : Fin 2) ^ p :=
    hL_ab _ hpL _ hqL
  let ρ : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift ![sl2Upper, sl2Lower]
  have hρ := congrArg (fun x => (ρ x).1 0 0) hcomm
  have hρ0 : ρ (FreeGroup.of 0) = sl2Upper := by simp [ρ]
  have hρ1 : ρ (FreeGroup.of 1) = sl2Lower := by simp [ρ]
  simp only [map_mul, map_pow, hρ0, hρ1] at hρ
  change ((sl2Upper ^ p).1 * (sl2Lower ^ q).1) 0 0 =
    ((sl2Lower ^ q).1 * (sl2Upper ^ p).1) 0 0 at hρ
  rw [sl2Upper_pow p, sl2Lower_pow q] at hρ
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hρ
  have hpz : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hqz : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  nlinarith

private lemma not_virtually_abelian_of_free_surjection {G Q : Type*} [Group G] [Group Q]
    (G' : Subgroup G) (hG' : G'.FiniteIndex)
    (hψ : ∃ ψ : G' →* Q, Function.Surjective ψ)
    (hι : ∃ ι : FreeGroup (Fin 2) →* Q, Function.Injective ι) :
    ¬ IsVirtuallyAbelian G := by
  rcases hψ with ⟨ψ, hψ_surj⟩
  rcases hι with ⟨ι, hι_inj⟩
  rintro ⟨H, hH_fin, hH_ab⟩
  have : G'.FiniteIndex := hG'
  have : H.FiniteIndex := hH_fin
  let K : Subgroup G' := H.subgroupOf G'
  have hK_fin : K.FiniteIndex := by
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    let f : G' ⧸ K → G ⧸ H := fun q =>
      Quotient.liftOn' q (fun x : G' => (QuotientGroup.mk (x : G) : G ⧸ H)) (by
        intro x y hxy
        have hmem : x⁻¹ * y ∈ K := (QuotientGroup.leftRel_apply).mp hxy
        exact QuotientGroup.eq.mpr hmem)
    have hf_inj : Function.Injective f := by
      intro q1 q2 hq
      induction q1 using QuotientGroup.induction_on with
      | H x =>
        induction q2 using QuotientGroup.induction_on with
        | H y =>
          have hq' : (QuotientGroup.mk (x : G) : G ⧸ H) = QuotientGroup.mk (y : G) := hq
          rw [QuotientGroup.eq] at hq' ⊢
          exact hq'
    have : Finite (G' ⧸ K) := Finite.of_injective f hf_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hK_ab : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
    intro x hx y hy
    exact Subtype.ext (hH_ab x.1 hx y.1 hy)
  let M : Subgroup Q := K.map ψ
  have hM_fin : M.FiniteIndex := by
    have : K.FiniteIndex := hK_fin
    have : Finite (G' ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    let f : G' ⧸ K → Q ⧸ M := fun q =>
      Quotient.liftOn' q (fun x : G' => (QuotientGroup.mk (ψ x) : Q ⧸ M)) (by
        intro x y hxy
        have hmem : x⁻¹ * y ∈ K := (QuotientGroup.leftRel_apply).mp hxy
        apply QuotientGroup.eq.mpr
        have : (ψ x)⁻¹ * ψ y = ψ (x⁻¹ * y) := by rw [map_mul, map_inv]
        rw [this]
        exact ⟨x⁻¹ * y, hmem, rfl⟩)
    have hf_surj : Function.Surjective f := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H y =>
        rcases hψ_surj y with ⟨x, rfl⟩
        exact ⟨QuotientGroup.mk x, rfl⟩
    have : Finite (Q ⧸ M) := Finite.of_surjective f hf_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hM_ab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hK_ab x hx y hy]
  let L : Subgroup (FreeGroup (Fin 2)) := M.comap ι
  have hL_fin : L.FiniteIndex := by
    have : M.FiniteIndex := hM_fin
    have : Finite (Q ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
    let f : FreeGroup (Fin 2) ⧸ L → Q ⧸ M := fun q =>
      Quotient.liftOn' q (fun x : FreeGroup (Fin 2) => (QuotientGroup.mk (ι x) : Q ⧸ M)) (by
        intro x y hxy
        have hmem : x⁻¹ * y ∈ L := (QuotientGroup.leftRel_apply).mp hxy
        apply QuotientGroup.eq.mpr
        have : (ι x)⁻¹ * ι y = ι (x⁻¹ * y) := by rw [map_mul, map_inv]
        rw [this]
        exact hmem)
    have hf_inj : Function.Injective f := by
      intro q1 q2 hq
      induction q1 using QuotientGroup.induction_on with
      | H x =>
        induction q2 using QuotientGroup.induction_on with
        | H y =>
          have hq' : (QuotientGroup.mk (ι x) : Q ⧸ M) = QuotientGroup.mk (ι y) := hq
          rw [QuotientGroup.eq] at hq' ⊢
          change ι (x⁻¹ * y) ∈ M
          simpa [map_mul, map_inv] using hq'
    have : Finite (FreeGroup (Fin 2) ⧸ L) := Finite.of_injective f hf_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hL_ab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x := by
    intro x hx y hy
    apply hι_inj
    rw [map_mul, map_mul]
    exact hM_ab (ι x) hx (ι y) hy
  exact freeGroup_fin2_not_virtually_abelian ⟨L, hL_fin, hL_ab⟩

/-- Proof of `elliptic_monodromy_virtually_abelian` (Appendix A.2 Part 2). -/
theorem elliptic_monodromy_virtually_abelian_proof :
    (∀ {G : Type*} [Group G] (a b : G) (m1 m2 : ℕ),
      Nat.Coprime m1 m2 → a ^ m1 = 1 → b ^ m2 = 1 → a * b = 1 → a = 1 ∧ b = 1) ∧
    (∀ (H : AddSubgroup (ℤ × ℤ)) (v1 v2 : ℤ × ℤ),
      v1 ∈ H → v2 ∈ H → sympForm2 v1 v2 ≠ 0 → Finite ((ℤ × ℤ) ⧸ H)) ∧
    (∀ {G : Type*} [Group G] (φ : G →* Multiplicative (ℤ × ℤ)),
      Function.Surjective φ → Finite φ.ker →
      (∀ x ∈ φ.ker, ∀ y ∈ φ.ker, x * y = y * x) →
      IsVirtuallyAbelian G) ∧
    (∀ {G Q : Type*} [Group G] [Group Q] (G' : Subgroup G),
      G'.FiniteIndex →
      (∃ ψ : G' →* Q, Function.Surjective ψ) →
      (∃ ι : FreeGroup (Fin 2) →* Q, Function.Injective ι) →
      ¬ IsVirtuallyAbelian G) := by
  exact ⟨fun a b m1 m2 => coprime_spindle_trivial a b m1 m2,
    noncollinear_finite_quotient,
    fun φ => finite_abelian_by_z2_virtually_abelian φ,
    fun G' => not_virtually_abelian_of_free_surjection G'⟩

end OkaSurfaces
