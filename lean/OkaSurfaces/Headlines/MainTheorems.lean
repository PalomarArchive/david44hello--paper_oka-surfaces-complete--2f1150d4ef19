/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core
public import OkaSurfaces.Defs.Inputs
import OkaSurfaces.Engines.OrbifoldAndStein
import OkaSurfaces.Engines.BlowupAndJet

/-!
# Consistency Witnesses and Conditional Headline Deductions (Theorems 1--4)

Pure-Mathlib proofs of:
- `nv_oka_analytic_framework_proof`, `nv_elliptic_puncture_input_proof`,
  `nv_minimal_puncture_input_proof`, `nv_surface_classification_input_proof`
  (concrete abstract inhabitance witnesses for the typed input records)
- `thm_1_special_elliptic_punctures_proof`,
  `thm_2_punctures_blowups_bimeromorphic_proof`,
  `thm_3_complete_enriques_kodaira_classification_proof`,
  `thm_4_kahler_six_way_and_invariance_proof`
  (conditional deductions of Theorems 1--4 from the explicit input records,
  directly invoking `orbifold_nonhyperbolic_classification_proof` and
  `iterated_blowup_exceptional_induction_proof`)
-/

@[expose] public section

namespace OkaSurfaces

/-! ### Part 2: Four Non-Vacuity Consistency Witnesses -/

private noncomputable def unitBlowupChain : ∀ m : ℕ, BlowupChain m Unit Unit
  | 0 => .nil
  | m + 1 =>
      .cons
        { proj := id
          center := ()
          hcenter := ⟨(), rfl⟩
          hbij := by
            have h1 : (id ⁻¹' ({()} : Set Unit))ᶜ = ∅ := by
              ext x; simp
            have h2 : ({()} : Set Unit)ᶜ = ∅ := by
              ext x; simp
            rw [h1, h2]
            exact Set.bijOn_empty id }
        (unitBlowupChain m)

private def minimalClassValid : MinimalSurfaceClass → Prop
  | .ruledHigherGenus g => 2 ≤ g
  | .properlyElliptic _ ms _ => ms.Pairwise (· ≤ ·) ∧ ∀ m ∈ ms, 2 ≤ m
  | _ => True

private noncomputable def witnessOkaFramework : OkaAnalyticFramework where
  Surf := MinimalSurfaceClass
  Pts := fun _ => Unit
  IsCompact := minimalClassValid
  IsMinimal := fun _ => True
  IsKahler := fun c => c.isKahler
  IsOka := fun c => c.isOkaClass
  IsOka1 := fun c => c.isOkaClass
  IsStronglyDominable := fun c => c.isOkaClass
  IsDominable := fun c => c.isOkaClass
  IsSpecial := fun c => c.isOkaClass
  puncture := fun c _ => c
  restrictSet := fun _ _ _ => ∅
  IsProperAnalytic := fun _ _ => True
  HasBiholo := Eq
  HasSurjHolo := Eq
  HasUnramCover := Eq
  biholo_oka := fun h ho => h ▸ ho
  surj_oka := fun h ho => h ▸ ho
  cover_oka_iff := fun h => h ▸ Iff.rfl
  oka_extend_analytic := fun _ _ _ ho => ho
  oka_imp_oka1 := fun _ ho => ho
  oka_imp_strongDom := fun _ ho => ho
  strongDom_imp_dom := fun _ hd => hd
  dom_imp_special := fun _ _ _ hd => hd

private noncomputable def witnessMinimalPunctureInput : MinimalPunctureInput where
  F := witnessOkaFramework
  HasBlowupChain := fun _ S1 S2 => S1 = S2
  blowup_realization := by
    intro m S_m S_0 hEq
    subst hEq
    refine ⟨unitBlowupChain m, rfl, trivial, rfl, ?_⟩
    intro F_S _
    exact ⟨trivial, rfl⟩
  blowup_comp := fun h1 h2 => h1.trans h2
  castelnuovo_contraction := fun S hS => ⟨S, 0, hS, trivial, rfl⟩
  IsBimeromorphic := Eq
  bimeromorphic_resolution := fun S1 S2 _ _ hEq => ⟨S1, 0, 0, rfl, hEq⟩
  minimal_finite_puncture := fun _ _ _ hOka _ _ => hOka

/-- Proof of `nv_oka_analytic_framework`. -/
theorem nv_oka_analytic_framework_proof : Nonempty OkaAnalyticFramework :=
  ⟨witnessOkaFramework⟩

/-- Proof of `nv_elliptic_puncture_input`. -/
theorem nv_elliptic_puncture_input_proof : Nonempty EllipticPunctureInput :=
  ⟨{ F := witnessOkaFramework
     EllSurf := Unit
     toSurf := fun _ => .rational
     baseGenus := fun _ => 0
     mults := fun _ => []
     hmults_sorted := fun _ => List.Pairwise.nil
     hmults_ge2 := fun _ _ hm => (List.not_mem_nil hm).elim
     case_good_spherical := fun _ _ _ _ => ⟨.rational, ∅, rfl, trivial, trivial⟩
     case_good_euclidean := fun _ _ _ _ => ⟨.rational, rfl, trivial⟩
     case_bad_spherical := fun _ _ _ _ => ⟨∅, trivial, trivial⟩ }⟩

/-- Proof of `nv_minimal_puncture_input`. -/
theorem nv_minimal_puncture_input_proof : Nonempty MinimalPunctureInput :=
  ⟨witnessMinimalPunctureInput⟩

/-- Proof of `nv_surface_classification_input`. -/
theorem nv_surface_classification_input_proof : Nonempty SurfaceClassificationInput :=
  ⟨{ M := witnessMinimalPunctureInput
     cls := id
     minimalModel := id
     hmin_compact := fun _ h => h
     hmin_minimal := fun _ _ => trivial
     hmin_bimeromorphic := fun _ _ => rfl
     hmin_cls := fun _ _ => rfl
     hcls_valid := fun _ h => h
     hkahler_iff := fun _ _ => Iff.rfl
     hminimal_oka_of_class := fun _ _ _ h => h
     hnonoka_not_oka1 := fun _ _ h => h
     pi1VirtuallyAbelian := fun c => match c with
       | .generalType => True
       | c => c.isOkaClass
     hpi1_va_kahler_leOne := by
       intro S _ _ hle
       cases S with
       | generalType => exact hle.elim
       | _ => exact Iff.rfl
     hspecial_kahler_iff := fun _ _ _ => Iff.rfl
     IsDiffeomorphic := Eq
     hdiffeo_pi1 := fun _ _ h => h ▸ Iff.rfl
     hdiffeo_kodaira := fun _ _ _ _ _ _ h => h ▸ rfl
     IsProperKahlerFamily := fun _ X =>
       (∀ b, minimalClassValid (X b) ∧ (X b).isKahler) ∧ ∀ b1 b2, X b1 = X b2
     hehresmann := fun h => h
     IsHomeomorphic := fun _ _ => True
     IsProperNonKahlerFamily := fun _ _ => True
     hbarlow_contrast := ⟨.generalType, .rational, trivial, trivial, rfl, trivial,
       trivial, trivial, rfl, trivial⟩
     henoki_kato_contrast := ⟨Bool, fun b => if b then .enoki else .inoueOrKato, true, false,
       trivial, trivial, rfl, trivial, rfl⟩ }⟩

/-! ### Part 3: Four Conditional Headline Applications (Theorems 1--4) -/

/-- Proof of `thm_1_special_elliptic_punctures` (Theorem 1). -/
theorem thm_1_special_elliptic_punctures_proof
    (I : EllipticPunctureInput) (E : I.EllSurf)
    (hχ : 0 ≤ orbifoldEulerChar (I.baseGenus E) (I.mults E))
    (Fset : Set (I.F.Pts (I.toSurf E))) (hF : Fset.Finite) :
    I.F.IsOka (I.F.puncture (I.toSurf E) Fset) := by
  have hsig : IsNonhyperbolicOrbifoldSignature (I.baseGenus E) (I.mults E) :=
    (orbifold_nonhyperbolic_classification_proof.1 (I.baseGenus E) (I.mults E)
      (I.hmults_sorted E) (I.hmults_ge2 E)).1.mp hχ
  rcases hsig with hgs | hge | hbs
  · rcases I.case_good_spherical E Fset hF hgs with ⟨S', A, hcov, hana, hoka⟩
    have hS' : I.F.IsOka S' := I.F.oka_extend_analytic S' A hana hoka
    exact (I.F.cover_oka_iff hcov).mp hS'
  · rcases I.case_good_euclidean E Fset hF hge with ⟨S', hcov, hS'⟩
    exact (I.F.cover_oka_iff hcov).mp hS'
  · rcases I.case_bad_spherical E Fset hF hbs with ⟨A, hana, hoka⟩
    exact I.F.oka_extend_analytic (I.F.puncture (I.toSurf E) Fset) A hana hoka

private lemma thm_2_step1_minimal_blowup
    (I : MinimalPunctureInput) {S0 S_tilde : I.F.Surf} {m : ℕ}
    (hcomp0 : I.F.IsCompact S0) (hmin0 : I.F.IsMinimal S0) (hoka0 : I.F.IsOka S0)
    (hchain : I.HasBlowupChain m S_tilde S0) :
    I.F.IsOka S_tilde := by
  rcases I.blowup_realization hchain with ⟨c, _, hana, hbiholo, _⟩
  have hfin : c.exceptionalImage.Finite :=
    (iterated_blowup_exceptional_induction_proof c).1
  have hoka_base : I.F.IsOka (I.F.puncture S0 c.exceptionalImage) :=
    I.minimal_finite_puncture S0 hcomp0 hmin0 hoka0 c.exceptionalImage hfin
  have hoka_open : I.F.IsOka (I.F.puncture S_tilde c.totalExceptional) :=
    I.F.biholo_oka hbiholo hoka_base
  exact I.F.oka_extend_analytic S_tilde c.totalExceptional hana hoka_open

/-- Proof of `thm_2_punctures_blowups_bimeromorphic` (Theorem 2). -/
theorem thm_2_punctures_blowups_bimeromorphic_proof
    (I : MinimalPunctureInput) :
    (∀ S : I.F.Surf, I.F.IsCompact S → I.F.IsOka S →
      ∀ F_S : Set (I.F.Pts S), F_S.Finite → I.F.IsOka (I.F.puncture S F_S)) ∧
    (∀ (S S_tilde : I.F.Surf) (m : ℕ), I.F.IsCompact S → I.F.IsOka S →
      I.HasBlowupChain m S_tilde S → I.F.IsOka S_tilde) ∧
    (∀ S1 S2 : I.F.Surf, I.F.IsCompact S1 → I.F.IsCompact S2 →
      I.IsBimeromorphic S1 S2 → (I.F.IsOka S1 ↔ I.F.IsOka S2)) := by
  have hpart1 :
      ∀ S : I.F.Surf, I.F.IsCompact S → I.F.IsOka S →
        ∀ F_S : Set (I.F.Pts S), F_S.Finite → I.F.IsOka (I.F.puncture S F_S) := by
    intro S hcomp hoka F_S hF_S
    rcases I.castelnuovo_contraction S hcomp with ⟨S0, m, hcomp0, hmin0, hchain⟩
    rcases I.blowup_realization hchain with ⟨c, hsurj, _, _, hpunc⟩
    have hoka0 : I.F.IsOka S0 := I.F.surj_oka hsurj hoka
    rcases hpunc F_S hF_S with ⟨hanaZ, hbiholoZ⟩
    have hfin0 : (c.exceptionalImage ∪ c.totalProj '' F_S).Finite :=
      ((iterated_blowup_exceptional_induction_proof c).2.2.2.2 F_S hF_S).1
    have hoka_base : I.F.IsOka (I.F.puncture S0 (c.exceptionalImage ∪ c.totalProj '' F_S)) :=
      I.minimal_finite_puncture S0 hcomp0 hmin0 hoka0 _ hfin0
    have hoka_open : I.F.IsOka (I.F.puncture (I.F.puncture S F_S) _) :=
      I.F.biholo_oka hbiholoZ hoka_base
    exact I.F.oka_extend_analytic (I.F.puncture S F_S) _ hanaZ hoka_open
  have hpart2 :
      ∀ (S S_tilde : I.F.Surf) (m : ℕ), I.F.IsCompact S → I.F.IsOka S →
        I.HasBlowupChain m S_tilde S → I.F.IsOka S_tilde := by
    intro S S_tilde m hcomp hoka hchain
    rcases I.castelnuovo_contraction S hcomp with ⟨S0, m2, hcomp0, hmin0, hchain0⟩
    rcases I.blowup_realization hchain0 with ⟨_, hsurj, _, _, _⟩
    have hoka0 : I.F.IsOka S0 := I.F.surj_oka hsurj hoka
    exact thm_2_step1_minimal_blowup I hcomp0 hmin0 hoka0 (I.blowup_comp hchain hchain0)
  have hpart3 :
      ∀ S1 S2 : I.F.Surf, I.F.IsCompact S1 → I.F.IsCompact S2 →
        I.IsBimeromorphic S1 S2 → (I.F.IsOka S1 ↔ I.F.IsOka S2) := by
    intro S1 S2 hcomp1 hcomp2 hbim
    rcases I.bimeromorphic_resolution S1 S2 hcomp1 hcomp2 hbim with
      ⟨Shat, m1, m2, hchain1, hchain2⟩
    constructor
    · intro hoka1
      have hhat : I.F.IsOka Shat := hpart2 S1 Shat m1 hcomp1 hoka1 hchain1
      rcases I.blowup_realization hchain2 with ⟨_, hsurj2, _, _, _⟩
      exact I.F.surj_oka hsurj2 hhat
    · intro hoka2
      have hhat : I.F.IsOka Shat := hpart2 S2 Shat m2 hcomp2 hoka2 hchain2
      rcases I.blowup_realization hchain1 with ⟨_, hsurj1, _, _, _⟩
      exact I.F.surj_oka hsurj1 hhat
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Proof of `thm_3_complete_enriques_kodaira_classification` (Theorem 3). -/
theorem thm_3_complete_enriques_kodaira_classification_proof
    (I : SurfaceClassificationInput) (S : I.M.F.Surf) (hS : I.M.F.IsCompact S) :
    (I.M.F.IsOka S ↔ I.M.F.IsOka1 S) ∧
    (I.M.F.IsOka S ↔ (I.cls (I.minimalModel S)).isOkaClass) ∧
    (∀ g ms k, I.cls S = .properlyElliptic g ms k →
      (I.M.F.IsOka S ↔ 0 ≤ orbifoldEulerChar g ms)) := by
  set S0 := I.minimalModel S
  have hcomp0 : I.M.F.IsCompact S0 := I.hmin_compact S hS
  have hmin0 : I.M.F.IsMinimal S0 := I.hmin_minimal S hS
  have hbim : I.M.IsBimeromorphic S S0 := I.hmin_bimeromorphic S hS
  have hcls0 : I.cls S0 = I.cls S := I.hmin_cls S hS
  have hbim_oka : I.M.F.IsOka S ↔ I.M.F.IsOka S0 :=
    (thm_2_punctures_blowups_bimeromorphic_proof I.M).2.2 S S0 hS hcomp0 hbim
  have hoka_iff_cls : I.M.F.IsOka S ↔ (I.cls S).isOkaClass := by
    constructor
    · intro hoka
      by_contra hnot
      exact I.hnonoka_not_oka1 S hS hnot (I.M.F.oka_imp_oka1 S hoka)
    · intro hcls
      have hcls' : (I.cls S0).isOkaClass := hcls0.symm ▸ hcls
      exact hbim_oka.mpr (I.hminimal_oka_of_class S0 hcomp0 hmin0 hcls')
  have hoka_iff_oka1 : I.M.F.IsOka S ↔ I.M.F.IsOka1 S := by
    constructor
    · exact I.M.F.oka_imp_oka1 S
    · intro hoka1
      have hcls : (I.cls S).isOkaClass := by
        by_contra hnot
        exact I.hnonoka_not_oka1 S hS hnot hoka1
      exact hoka_iff_cls.mpr hcls
  have hoka_iff_cls0 : I.M.F.IsOka S ↔ (I.cls S0).isOkaClass := by
    rw [hcls0]
    exact hoka_iff_cls
  refine ⟨hoka_iff_oka1, hoka_iff_cls0, ?_⟩
  intro g ms k hpe
  have hval := I.hcls_valid S hS
  rw [hpe] at hval
  rw [hoka_iff_cls, hpe]
  exact (orbifold_nonhyperbolic_classification_proof.1 g ms hval.1 hval.2).1.symm

private lemma isOkaClass_imp_leOne (c : MinimalSurfaceClass) (h : c.isOkaClass) :
    c.kodairaDim.leOne := by
  cases c <;> simp [MinimalSurfaceClass.isOkaClass, MinimalSurfaceClass.kodairaDim,
    KodairaDim.leOne] at h ⊢

/-- Proof of `thm_4_kahler_six_way_and_invariance` (Theorem 4). -/
theorem thm_4_kahler_six_way_and_invariance_proof
    (I : SurfaceClassificationInput) :
    (∀ S : I.M.F.Surf, I.M.F.IsCompact S → I.M.F.IsKahler S →
      (I.M.F.IsOka S ↔ I.M.F.IsOka1 S) ∧
      (I.M.F.IsOka S ↔ I.M.F.IsStronglyDominable S) ∧
      (I.M.F.IsOka S ↔ I.M.F.IsDominable S) ∧
      (I.M.F.IsOka S ↔ I.M.F.IsSpecial S) ∧
      (I.M.F.IsOka S ↔ ((I.cls S).kodairaDim.leOne ∧ I.pi1VirtuallyAbelian S))) ∧
    (∀ S1 S2 : I.M.F.Surf, I.M.F.IsCompact S1 → I.M.F.IsCompact S2 →
      I.M.F.IsKahler S1 → I.M.F.IsKahler S2 → I.IsDiffeomorphic S1 S2 →
      (I.M.F.IsOka S1 ↔ I.M.F.IsOka S2)) ∧
    (∀ (Base : Type) (X : Base → I.M.F.Surf), I.IsProperKahlerFamily Base X →
      ∀ b0 b : Base, I.M.F.IsOka (X b0) → I.M.F.IsOka (X b)) ∧
    (∃ S_barlow S_rat : I.M.F.Surf,
      I.M.F.IsCompact S_barlow ∧ I.M.F.IsKahler S_barlow ∧
      I.M.F.IsCompact S_rat ∧ I.M.F.IsKahler S_rat ∧
      I.IsHomeomorphic S_barlow S_rat ∧ ¬ I.M.F.IsOka S_barlow ∧ I.M.F.IsOka S_rat) ∧
    (∃ (Base : Type) (X : Base → I.M.F.Surf) (b0 b1 : Base),
      I.IsProperNonKahlerFamily Base X ∧
      I.M.F.IsCompact (X b0) ∧ ¬ I.M.F.IsKahler (X b0) ∧
      I.M.F.IsCompact (X b1) ∧ ¬ I.M.F.IsKahler (X b1) ∧
      I.M.F.IsOka (X b0) ∧ ¬ I.M.F.IsOka (X b1)) := by
  have hoka_cls : ∀ S, I.M.F.IsCompact S → (I.M.F.IsOka S ↔ (I.cls S).isOkaClass) := by
    intro S hS
    have h3 := (thm_3_complete_enriques_kodaira_classification_proof I S hS).2.1
    rw [I.hmin_cls S hS] at h3
    exact h3
  have hsix :
      ∀ S : I.M.F.Surf, I.M.F.IsCompact S → I.M.F.IsKahler S →
        (I.M.F.IsOka S ↔ I.M.F.IsOka1 S) ∧
        (I.M.F.IsOka S ↔ I.M.F.IsStronglyDominable S) ∧
        (I.M.F.IsOka S ↔ I.M.F.IsDominable S) ∧
        (I.M.F.IsOka S ↔ I.M.F.IsSpecial S) ∧
        (I.M.F.IsOka S ↔ ((I.cls S).kodairaDim.leOne ∧ I.pi1VirtuallyAbelian S)) := by
    intro S hS hK
    have h12 : I.M.F.IsOka S ↔ I.M.F.IsOka1 S :=
      (thm_3_complete_enriques_kodaira_classification_proof I S hS).1
    have h15 : I.M.F.IsOka S ↔ I.M.F.IsSpecial S :=
      (hoka_cls S hS).trans (I.hspecial_kahler_iff S hS hK).symm
    have h13 : I.M.F.IsOka S ↔ I.M.F.IsStronglyDominable S :=
      ⟨I.M.F.oka_imp_strongDom S, fun hsd =>
        h15.mpr (I.M.F.dom_imp_special S hS hK (I.M.F.strongDom_imp_dom S hsd))⟩
    have h14 : I.M.F.IsOka S ↔ I.M.F.IsDominable S :=
      ⟨fun ho => I.M.F.strongDom_imp_dom S (I.M.F.oka_imp_strongDom S ho),
       fun hd => h15.mpr (I.M.F.dom_imp_special S hS hK hd)⟩
    have h16 : I.M.F.IsOka S ↔ ((I.cls S).kodairaDim.leOne ∧ I.pi1VirtuallyAbelian S) := by
      constructor
      · intro ho
        have hc : (I.cls S).isOkaClass := (hoka_cls S hS).mp ho
        have hle : (I.cls S).kodairaDim.leOne := isOkaClass_imp_leOne (I.cls S) hc
        exact ⟨hle, (I.hpi1_va_kahler_leOne S hS hK hle).mpr hc⟩
      · rintro ⟨hle, hva⟩
        exact (hoka_cls S hS).mpr ((I.hpi1_va_kahler_leOne S hS hK hle).mp hva)
    exact ⟨h12, h13, h14, h15, h16⟩
  have hdiffeo :
      ∀ S1 S2 : I.M.F.Surf, I.M.F.IsCompact S1 → I.M.F.IsCompact S2 →
        I.M.F.IsKahler S1 → I.M.F.IsKahler S2 → I.IsDiffeomorphic S1 S2 →
        (I.M.F.IsOka S1 ↔ I.M.F.IsOka S2) := by
    intro S1 S2 hC1 hC2 hK1 hK2 hD
    rw [(hsix S1 hC1 hK1).2.2.2.2, (hsix S2 hC2 hK2).2.2.2.2]
    have hkd := I.hdiffeo_kodaira S1 S2 hC1 hC2 hK1 hK2 hD
    have hpi := I.hdiffeo_pi1 S1 S2 hD
    rw [hkd, hpi]
  have hehr :
      ∀ (Base : Type) (X : Base → I.M.F.Surf), I.IsProperKahlerFamily Base X →
        ∀ b0 b : Base, I.M.F.IsOka (X b0) → I.M.F.IsOka (X b) := by
    intro Base X hfam b0 b hoka0
    rcases I.hehresmann hfam with ⟨hCK, hD⟩
    exact (hdiffeo (X b0) (X b) (hCK b0).1 (hCK b).1 (hCK b0).2 (hCK b).2 (hD b0 b)).mp hoka0
  have hbarlow :
      ∃ S_barlow S_rat : I.M.F.Surf,
        I.M.F.IsCompact S_barlow ∧ I.M.F.IsKahler S_barlow ∧
        I.M.F.IsCompact S_rat ∧ I.M.F.IsKahler S_rat ∧
        I.IsHomeomorphic S_barlow S_rat ∧ ¬ I.M.F.IsOka S_barlow ∧ I.M.F.IsOka S_rat := by
    rcases I.hbarlow_contrast with
      ⟨Sb, Sr, hCb, hKb, hclsb, _, hCr, hKr, hclsr, hhom⟩
    refine ⟨Sb, Sr, hCb, hKb, hCr, hKr, hhom, ?_, ?_⟩
    · intro hokab
      have hc := (hoka_cls Sb hCb).mp hokab
      rw [hclsb] at hc
      exact hc
    · apply (hoka_cls Sr hCr).mpr
      rw [hclsr]
      trivial
  have henoki :
      ∃ (Base : Type) (X : Base → I.M.F.Surf) (b0 b1 : Base),
        I.IsProperNonKahlerFamily Base X ∧
        I.M.F.IsCompact (X b0) ∧ ¬ I.M.F.IsKahler (X b0) ∧
        I.M.F.IsCompact (X b1) ∧ ¬ I.M.F.IsKahler (X b1) ∧
        I.M.F.IsOka (X b0) ∧ ¬ I.M.F.IsOka (X b1) := by
    rcases I.henoki_kato_contrast with
      ⟨Base, X, b0, b1, hfam, hC0, hcls0, hC1, hcls1⟩
    refine ⟨Base, X, b0, b1, hfam, hC0, ?_, hC1, ?_, ?_, ?_⟩
    · intro hK0
      have hk := (I.hkahler_iff (X b0) hC0).mp hK0
      rw [hcls0] at hk
      exact hk
    · intro hK1
      have hk := (I.hkahler_iff (X b1) hC1).mp hK1
      rw [hcls1] at hk
      exact hk
    · apply (hoka_cls (X b0) hC0).mpr
      rw [hcls0]
      trivial
    · intro hoka1
      have hc := (hoka_cls (X b1) hC1).mp hoka1
      rw [hcls1] at hc
      exact hc
  exact ⟨hsix, hdiffeo, hehr, hbarlow, henoki⟩

end OkaSurfaces
