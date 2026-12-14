/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core

/-!
# Blow-Up Chain Induction and General-Type Jet-Differential Obstruction

Pure-Mathlib proofs of:
- `iterated_blowup_exceptional_induction_proof` (Section 6, Theorem 2 Steps 1--2)
- `gen_type_jet_vanishing_contradiction_proof` (Section 7, Proposition 7.1)
-/

@[expose] public section

namespace OkaSurfaces

universe u

private lemma BlowupStep.proj_surjective {X Y : Type u} (step : BlowupStep X Y) :
    Function.Surjective step.proj := by
  intro y
  by_cases hy : y = step.center
  · rw [hy]
    exact step.hcenter
  · have hmem : y ∈ ({step.center} : Set Y)ᶜ := hy
    rcases step.hbij.2.2 hmem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩

private lemma blowup_chain_core :
    ∀ {m : ℕ} {X Y : Type u} (c : BlowupChain m X Y),
      c.exceptionalImage.Finite ∧
      c.exceptionalImage.ncard ≤ m ∧
      c.totalExceptional = c.totalProj ⁻¹' c.exceptionalImage ∧
      Set.BijOn c.totalProj c.totalExceptionalᶜ c.exceptionalImageᶜ
  | 0, X, _, .nil => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [BlowupChain.exceptionalImage, BlowupChain.totalExceptional]
      · simp [BlowupChain.exceptionalImage, BlowupChain.totalExceptional]
      · simp [BlowupChain.exceptionalImage, BlowupChain.totalExceptional, BlowupChain.totalProj]
      · simp only [BlowupChain.exceptionalImage, BlowupChain.totalExceptional,
          BlowupChain.totalProj, Set.image_empty, Set.compl_empty]
        exact Set.bijOn_id Set.univ
  | m + 1, X, Z, .cons step rest => by
      rcases blowup_chain_core rest with ⟨hfin_r, hcard_r, hpre_r, hbij_r⟩
      have hsurj : Function.Surjective step.proj := step.proj_surjective
      have himg_eq :
          (BlowupChain.cons step rest).exceptionalImage =
            insert (rest.totalProj step.center) rest.exceptionalImage := by
        change (rest.totalProj ∘ step.proj) ''
            (step.proj ⁻¹' (rest.totalExceptional ∪ {step.center})) =
          insert (rest.totalProj step.center) (rest.totalProj '' rest.totalExceptional)
        rw [Set.image_comp, Set.image_preimage_eq _ hsurj, Set.image_union, Set.image_singleton,
          Set.union_singleton]
      have hfin : (BlowupChain.cons step rest).exceptionalImage.Finite := by
        rw [himg_eq]
        exact hfin_r.insert (rest.totalProj step.center)
      have hcard : (BlowupChain.cons step rest).exceptionalImage.ncard ≤ m + 1 := by
        rw [himg_eq]
        exact le_trans (Set.ncard_insert_le _ _) (Nat.add_le_add_right hcard_r 1)
      have hpre :
          (BlowupChain.cons step rest).totalExceptional =
            (BlowupChain.cons step rest).totalProj ⁻¹'
              (BlowupChain.cons step rest).exceptionalImage := by
        ext x
        rw [himg_eq]
        simp only [BlowupChain.totalExceptional, BlowupChain.totalProj, Set.mem_preimage,
          Function.comp_apply, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · intro hx
          rcases hx with hx | hx
          · right
            rw [hpre_r] at hx
            exact hx
          · left
            rw [hx]
        · intro hx
          rcases hx with hx | hx
          · by_cases hcx : step.proj x ∈ rest.totalExceptional
            · exact Or.inl hcx
            · by_cases hcc : step.center ∈ rest.totalExceptional
              · rw [hpre_r] at hcc
                have hmem : step.proj x ∈ rest.totalProj ⁻¹' rest.exceptionalImage := by
                  show rest.totalProj (step.proj x) ∈ rest.exceptionalImage
                  rw [hx]
                  exact hcc
                rw [← hpre_r] at hmem
                exact Or.inl hmem
              · right
                exact hbij_r.injOn hcx hcc hx
          · left
            rw [hpre_r]
            exact hx
      have hbij :
          Set.BijOn (BlowupChain.cons step rest).totalProj
            (BlowupChain.cons step rest).totalExceptionalᶜ
            (BlowupChain.cons step rest).exceptionalImageᶜ := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rw [hpre] at hx
          exact hx
        · intro x1 hx1 x2 hx2 hEq
          have hx1' : step.proj x1 ≠ step.center ∧ step.proj x1 ∉ rest.totalExceptional := by
            simpa [BlowupChain.totalExceptional, Set.mem_compl_iff, Set.mem_preimage,
              Set.mem_union, Set.mem_singleton_iff, not_or] using hx1
          have hx2' : step.proj x2 ≠ step.center ∧ step.proj x2 ∉ rest.totalExceptional := by
            simpa [BlowupChain.totalExceptional, Set.mem_compl_iff, Set.mem_preimage,
              Set.mem_union, Set.mem_singleton_iff, not_or] using hx2
          have hp_eq : step.proj x1 = step.proj x2 :=
            hbij_r.injOn hx1'.2 hx2'.2 hEq
          exact step.hbij.injOn hx1'.1 hx2'.1 hp_eq
        · intro z hz
          rw [himg_eq] at hz
          have hz' : z ≠ rest.totalProj step.center ∧ z ∉ rest.exceptionalImage := by
            simpa [Set.mem_compl_iff, Set.mem_insert_iff, not_or] using hz
          rcases hbij_r.surjOn hz'.2 with ⟨y, hy_not_exc, hy_eq⟩
          have hy_ne_center : y ≠ step.center := by
            intro hyc
            exact hz'.1 (hyc ▸ hy_eq.symm)
          rcases step.hbij.surjOn hy_ne_center with ⟨x, hx_not_c, hx_eq⟩
          refine ⟨x, ?_, ?_⟩
          · intro hx_exc
            simp only [BlowupChain.totalExceptional, Set.mem_preimage, Set.mem_union,
              Set.mem_singleton_iff] at hx_exc
            rw [hx_eq] at hx_exc
            rcases hx_exc with h1 | h2
            · exact hy_not_exc h1
            · exact hy_ne_center h2
          · simp only [BlowupChain.totalProj, Function.comp_apply, hx_eq, hy_eq]
      exact ⟨hfin, hcard, hpre, hbij⟩

/-- Proof of `iterated_blowup_exceptional_induction` (Section 6, Theorem 2 Steps 1--2). -/
theorem iterated_blowup_exceptional_induction_proof :
    ∀ {m : ℕ} {X Y : Type u} (c : BlowupChain m X Y),
      c.exceptionalImage.Finite ∧
      c.exceptionalImage.ncard ≤ m ∧
      c.totalExceptional = c.totalProj ⁻¹' c.exceptionalImage ∧
      Set.BijOn c.totalProj c.totalExceptionalᶜ c.exceptionalImageᶜ ∧
      ∀ F_S : Set X, F_S.Finite →
        let F0 : Set Y := c.exceptionalImage ∪ c.totalProj '' F_S
        let Z : Set X := (c.totalExceptional ∪ c.totalProj ⁻¹' (c.totalProj '' F_S)) \ F_S
        F0.Finite ∧ Set.BijOn c.totalProj (F_Sᶜ \ Z) F0ᶜ := by
  intro m X Y c
  rcases blowup_chain_core c with ⟨hfin, hcard, hpre, hbij⟩
  refine ⟨hfin, hcard, hpre, hbij, ?_⟩
  intro F_S hF_S
  dsimp only
  refine ⟨hfin.union (hF_S.image c.totalProj), ?_⟩
  have hdom :
      F_Sᶜ \ ((c.totalExceptional ∪ c.totalProj ⁻¹' (c.totalProj '' F_S)) \ F_S) =
        c.totalProj ⁻¹' (c.exceptionalImage ∪ c.totalProj '' F_S)ᶜ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage]
    constructor
    · rintro ⟨hxFS, hnotZ⟩
      rintro (himg | hFSimg)
      · exact hnotZ ⟨Or.inl (hpre ▸ himg), hxFS⟩
      · exact hnotZ ⟨Or.inr hFSimg, hxFS⟩
    · intro hnotF0
      have hxFS : x ∉ F_S := fun hx => hnotF0 (Or.inr ⟨x, hx, rfl⟩)
      refine ⟨hxFS, ?_⟩
      rintro ⟨hExc | hPreFS, _⟩
      · rw [hpre] at hExc
        exact hnotF0 (Or.inl hExc)
      · exact hnotF0 (Or.inr hPreFS)
  rw [hdom]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hx
  · intro x1 hx1 x2 hx2 hEq
    have hx1' : x1 ∈ c.totalExceptionalᶜ := by
      intro h1
      rw [hpre] at h1
      exact hx1 (Or.inl h1)
    have hx2' : x2 ∈ c.totalExceptionalᶜ := by
      intro h2
      rw [hpre] at h2
      exact hx2 (Or.inl h2)
    exact hbij.injOn hx1' hx2' hEq
  · intro y hy
    have hy' : y ∈ c.exceptionalImageᶜ := fun h => hy (Or.inl h)
    rcases hbij.surjOn hy' with ⟨x, _, hx_eq⟩
    refine ⟨x, ?_, hx_eq⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, hx_eq]
    exact hy

/-- Proof of `gen_type_jet_vanishing_contradiction` (Section 7, Proposition 7.1). -/
theorem gen_type_jet_vanishing_contradiction_proof
    {X Curve : Type*} {Jet : X → Type*}
    (jetAt0 : Curve → Σ x : X, Jet x)
    (P : (Σ x : X, Jet x) → ℂ)
    (hnonzero : ∃ (x0 : X) (j0 : Jet x0), P ⟨x0, j0⟩ ≠ 0)
    (hvanish : ∀ F : Curve, P (jetAt0 F) = 0) :
    ¬ (∀ (x0 : X) (j0 : Jet x0), ∃ F : Curve, jetAt0 F = ⟨x0, j0⟩) := by
  intro hinterp
  rcases hnonzero with ⟨x0, j0, hne⟩
  rcases hinterp x0 j0 with ⟨F, hF⟩
  have h0 : P ⟨x0, j0⟩ = 0 := by
    rw [← hF]
    exact hvanish F
  exact hne h0

end OkaSurfaces
