/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core

/-!
# Explicit External-Input Records for Compact Complex Oka Surfaces

These typed records isolate both external complex-analytic / Oka-theory theorems
cited from the literature (`ADGWX26a`, `AF25`, `BHPV04`, `BL00b`, `Cam04`, `Dem11`,
`Eno81`, `FK92`, `FL14`, `For17`, `FQ95`, `GSS26`, `K3Oka26`, `Kod66`, `Rud87`) and
the unformalized complex-geometric steps of the present paper (`case_*`,
`minimal_finite_puncture`, `hminimal_oka_of_class`, `hnonoka_not_oka1`,
`hpi1_va_kahler_leOne`) from the 10 unconditional pure-Mathlib engines proved under
`OkaSurfaces/Engines/`. Consequently, the four headline declarations (`thm_1`--`thm_4`)
are abstract conditional reductions from these explicit premise records.

Every record is inhabited by a concrete abstract consistency witness (`nv_*`) in
`OkaSurfaces.Paper.Statements`.
-/

@[expose] public section

namespace OkaSurfaces

/-- Axiomatic interface for connected complex surfaces and the cited foundational
Oka-theory properties (`ADGWX26a`, `For17`, `AF25`, `Cam04`). -/
structure OkaAnalyticFramework where
  Surf : Type
  Pts : Surf → Type
  IsCompact : Surf → Prop
  IsMinimal : Surf → Prop
  IsKahler : Surf → Prop
  IsOka : Surf → Prop
  IsOka1 : Surf → Prop
  IsStronglyDominable : Surf → Prop
  IsDominable : Surf → Prop
  IsSpecial : Surf → Prop
  puncture : (S : Surf) → Set (Pts S) → Surf
  restrictSet : ∀ (S : Surf) (A : Set (Pts S)), Set (Pts S) → Set (Pts (puncture S A))
  IsProperAnalytic : (S : Surf) → Set (Pts S) → Prop
  HasBiholo : Surf → Surf → Prop
  HasSurjHolo : Surf → Surf → Prop
  HasUnramCover : Surf → Surf → Prop
  biholo_oka : ∀ {X Y}, HasBiholo X Y → IsOka Y → IsOka X
  surj_oka : ∀ {X Y}, HasSurjHolo X Y → IsOka X → IsOka Y
  cover_oka_iff : ∀ {X Y}, HasUnramCover X Y → (IsOka X ↔ IsOka Y)
  oka_extend_analytic : ∀ (S : Surf) (A : Set (Pts S)),
    IsProperAnalytic S A → IsOka (puncture S A) → IsOka S
  oka_imp_oka1 : ∀ S, IsOka S → IsOka1 S
  oka_imp_strongDom : ∀ S, IsOka S → IsStronglyDominable S
  strongDom_imp_dom : ∀ S, IsStronglyDominable S → IsDominable S
  dom_imp_special : ∀ S, IsCompact S → IsKahler S → IsDominable S → IsSpecial S

/-- External analytic inputs for Theorem 1 (`FK92` orbifold uniformization, Lemma 3.1
unramified base change, `BL00b` / Appendix A.1 global section and fiberwise exponential
map, `Rud87` Weierstrass/Mittag-Leffler interpolation feeding Proposition 2.1, and
`ADGWX26a` analytic-subset extension / covering descent). -/
structure EllipticPunctureInput where
  F : OkaAnalyticFramework
  EllSurf : Type
  toSurf : EllSurf → F.Surf
  baseGenus : EllSurf → ℕ
  mults : EllSurf → List ℕ
  hmults_sorted : ∀ E, (mults E).Pairwise (· ≤ ·)
  hmults_ge2 : ∀ E, ∀ m ∈ mults E, 2 ≤ m
  case_good_spherical : ∀ (E : EllSurf) (Fset : Set (F.Pts (toSurf E))), Fset.Finite →
    IsGoodSphericalOrbifold (baseGenus E) (mults E) →
    ∃ (S' : F.Surf) (A : Set (F.Pts S')),
      F.HasUnramCover S' (F.puncture (toSurf E) Fset) ∧
      F.IsProperAnalytic S' A ∧
      F.IsOka (F.puncture S' A)
  case_good_euclidean : ∀ (E : EllSurf) (Fset : Set (F.Pts (toSurf E))), Fset.Finite →
    IsGoodEuclideanOrbifold (baseGenus E) (mults E) →
    ∃ S' : F.Surf,
      F.HasUnramCover S' (F.puncture (toSurf E) Fset) ∧
      F.IsOka S'
  case_bad_spherical : ∀ (E : EllSurf) (Fset : Set (F.Pts (toSurf E))), Fset.Finite →
    IsBadSphericalOrbifold (baseGenus E) (mults E) →
    ∃ A : Set (F.Pts (F.puncture (toSurf E) Fset)),
      F.IsProperAnalytic (F.puncture (toSurf E) Fset) A ∧
      F.IsOka (F.puncture (F.puncture (toSurf E) Fset) A)

/-- External inputs for Theorem 2 (Castelnuovo contraction, bimeromorphic blow-up
resolution, realization of `BlowupChain` as analytic blow-ups, and the combined
Finite-Puncture Theorem for Minimal Oka Surfaces from Theorem 1, Propositions 4.1--4.6,
and Theorem 5.1). -/
structure MinimalPunctureInput where
  F : OkaAnalyticFramework
  HasBlowupChain : ℕ → F.Surf → F.Surf → Prop
  blowup_realization : ∀ {m : ℕ} {S_m S_0 : F.Surf}, HasBlowupChain m S_m S_0 →
    ∃ c : BlowupChain m (F.Pts S_m) (F.Pts S_0),
      F.HasSurjHolo S_m S_0 ∧
      F.IsProperAnalytic S_m c.totalExceptional ∧
      F.HasBiholo (F.puncture S_m c.totalExceptional) (F.puncture S_0 c.exceptionalImage) ∧
      (∀ F_S : Set (F.Pts S_m), F_S.Finite →
        let Z : Set (F.Pts (F.puncture S_m F_S)) :=
          F.restrictSet S_m F_S ((c.totalExceptional ∪ c.totalProj ⁻¹' (c.totalProj '' F_S)) \ F_S)
        F.IsProperAnalytic (F.puncture S_m F_S) Z ∧
        F.HasBiholo (F.puncture (F.puncture S_m F_S) Z)
          (F.puncture S_0 (c.exceptionalImage ∪ c.totalProj '' F_S)))
  blowup_comp : ∀ {m1 m2 : ℕ} {S2 S1 S0 : F.Surf},
    HasBlowupChain m1 S2 S1 → HasBlowupChain m2 S1 S0 → HasBlowupChain (m1 + m2) S2 S0
  castelnuovo_contraction : ∀ S : F.Surf, F.IsCompact S →
    ∃ (S0 : F.Surf) (m : ℕ), F.IsCompact S0 ∧ F.IsMinimal S0 ∧ HasBlowupChain m S S0
  IsBimeromorphic : F.Surf → F.Surf → Prop
  bimeromorphic_resolution : ∀ S1 S2 : F.Surf, F.IsCompact S1 → F.IsCompact S2 →
    IsBimeromorphic S1 S2 →
    ∃ (Shat : F.Surf) (m1 m2 : ℕ), HasBlowupChain m1 Shat S1 ∧ HasBlowupChain m2 Shat S2
  minimal_finite_puncture : ∀ S0 : F.Surf, F.IsCompact S0 → F.IsMinimal S0 → F.IsOka S0 →
    ∀ F0 : Set (F.Pts S0), F0.Finite → F.IsOka (F.puncture S0 F0)

/-- External inputs for Theorems 3 and 4 (Enriques--Kodaira minimal-model taxonomy,
non-Oka-1 obstructions via Proposition 7.1 / Lemma 6.1 / `AF25`, Kähler specialness and
`π₁` virtual abelianness via `Cam04` / Appendix A.2, `FQ95` smooth invariance of `κ`,
Ehresmann's theorem, and the sharp homeomorphism / non-Kähler contrast surfaces). -/
structure SurfaceClassificationInput where
  M : MinimalPunctureInput
  cls : M.F.Surf → MinimalSurfaceClass
  minimalModel : M.F.Surf → M.F.Surf
  hmin_compact : ∀ S, M.F.IsCompact S → M.F.IsCompact (minimalModel S)
  hmin_minimal : ∀ S, M.F.IsCompact S → M.F.IsMinimal (minimalModel S)
  hmin_bimeromorphic : ∀ S, M.F.IsCompact S → M.IsBimeromorphic S (minimalModel S)
  hmin_cls : ∀ S, M.F.IsCompact S → cls (minimalModel S) = cls S
  hcls_valid : ∀ S, M.F.IsCompact S →
    match cls S with
    | .ruledHigherGenus g => 2 ≤ g
    | .properlyElliptic _ ms _ => ms.Pairwise (· ≤ ·) ∧ ∀ m ∈ ms, 2 ≤ m
    | _ => True
  hkahler_iff : ∀ S, M.F.IsCompact S → (M.F.IsKahler S ↔ (cls S).isKahler)
  hminimal_oka_of_class : ∀ S0, M.F.IsCompact S0 → M.F.IsMinimal S0 →
    (cls S0).isOkaClass → M.F.IsOka S0
  hnonoka_not_oka1 : ∀ S, M.F.IsCompact S → ¬ (cls S).isOkaClass → ¬ M.F.IsOka1 S
  pi1VirtuallyAbelian : M.F.Surf → Prop
  hpi1_va_kahler_leOne : ∀ S, M.F.IsCompact S → M.F.IsKahler S →
    (cls S).kodairaDim.leOne → (pi1VirtuallyAbelian S ↔ (cls S).isOkaClass)
  hspecial_kahler_iff : ∀ S, M.F.IsCompact S → M.F.IsKahler S →
    (M.F.IsSpecial S ↔ (cls S).isOkaClass)
  IsDiffeomorphic : M.F.Surf → M.F.Surf → Prop
  hdiffeo_pi1 : ∀ S1 S2, IsDiffeomorphic S1 S2 →
    (pi1VirtuallyAbelian S1 ↔ pi1VirtuallyAbelian S2)
  hdiffeo_kodaira : ∀ S1 S2, M.F.IsCompact S1 → M.F.IsCompact S2 →
    M.F.IsKahler S1 → M.F.IsKahler S2 → IsDiffeomorphic S1 S2 →
    (cls S1).kodairaDim = (cls S2).kodairaDim
  /-- Proper holomorphic submersion over a connected complex-manifold base with
  connected compact Kähler surface fibers. -/
  IsProperKahlerFamily : ∀ (Base : Type), (Base → M.F.Surf) → Prop
  hehresmann : ∀ {Base : Type} {X : Base → M.F.Surf}, IsProperKahlerFamily Base X →
    (∀ b, M.F.IsCompact (X b) ∧ M.F.IsKahler (X b)) ∧
    (∀ b1 b2, IsDiffeomorphic (X b1) (X b2))
  IsHomeomorphic : M.F.Surf → M.F.Surf → Prop
  /-- Proper holomorphic submersion over a connected base with compact (possibly
  non-Kähler) complex surface fibers (e.g. the Enoki-to-Kato family of `[FL14]`). -/
  IsProperNonKahlerFamily : ∀ (Base : Type), (Base → M.F.Surf) → Prop
  hbarlow_contrast : ∃ S_barlow S_rat : M.F.Surf,
    M.F.IsCompact S_barlow ∧ M.F.IsKahler S_barlow ∧
    cls S_barlow = .generalType ∧ pi1VirtuallyAbelian S_barlow ∧
    M.F.IsCompact S_rat ∧ M.F.IsKahler S_rat ∧ cls S_rat = .rational ∧
    IsHomeomorphic S_barlow S_rat
  henoki_kato_contrast : ∃ (Base : Type) (X : Base → M.F.Surf) (b0 b1 : Base),
    IsProperNonKahlerFamily Base X ∧
    M.F.IsCompact (X b0) ∧ cls (X b0) = .enoki ∧
    M.F.IsCompact (X b1) ∧ cls (X b1) = .inoueOrKato

end OkaSurfaces
