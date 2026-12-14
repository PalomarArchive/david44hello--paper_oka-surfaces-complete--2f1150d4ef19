/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Pure-Mathlib Definitions for Compact Complex Oka Surfaces

Shared definitions for orbifold Euler characteristics and nonhyperbolic signatures,
Hopf contractions and period lattices, translation-invariant metrics (Lemma 5.3),
iterated point blow-up chains (Theorem 2), symplectic transvections in `SL₂(ℤ)` and
virtual abelianness (Appendix A.2), and the Enriques--Kodaira minimal-model taxonomy
(Theorems 3 and 4).
-/

@[expose] public section

namespace OkaSurfaces

open scoped BigOperators Matrix

/-! ### 1. One-Dimensional Complex Orbifold Invariants (Section 3, Theorems 1 & 3) -/

/-- Campana orbifold Euler characteristic `χ_orb(C, Δ) = 2 - 2g - ∑_s (1 - 1/m_s)`
for a compact Riemann surface of genus `g` and finite multiplicity list `ms`. -/
def orbifoldEulerChar (g : ℕ) (ms : List ℕ) : ℚ :=
  2 - 2 * (g : ℚ) - (ms.map (fun m : ℕ => (1 : ℚ) - 1 / (m : ℚ))).sum

/-- Good spherical orbifolds (`χ_orb > 0`, good): `C ≅ ℙ¹` with sorted multiplicity
signature `[]`, `[m, m]` (`m ≥ 2`), `[2, 2, n]` (`n ≥ 2`), `[2, 3, 3]`, `[2, 3, 4]`,
or `[2, 3, 5]`. -/
def IsGoodSphericalOrbifold (g : ℕ) (ms : List ℕ) : Prop :=
  g = 0 ∧
    (ms = [] ∨
     (∃ m : ℕ, 2 ≤ m ∧ ms = [m, m]) ∨
     (∃ n : ℕ, 2 ≤ n ∧ ms = [2, 2, n]) ∨
     ms = [2, 3, 3] ∨
     ms = [2, 3, 4] ∨
     ms = [2, 3, 5])

/-- Good Euclidean orbifolds (`χ_orb = 0`): either `g = 1` with no multiple fibers,
or `g = 0` with sorted signature `[2, 2, 2, 2]`, `[2, 3, 6]`, `[2, 4, 4]`, or `[3, 3, 3]`. -/
def IsGoodEuclideanOrbifold (g : ℕ) (ms : List ℕ) : Prop :=
  (g = 1 ∧ ms = []) ∨
  (g = 0 ∧ (ms = [2, 2, 2, 2] ∨ ms = [2, 3, 6] ∨ ms = [2, 4, 4] ∨ ms = [3, 3, 3]))

/-- Bad spherical orbifolds (`χ_orb > 0`, bad): teardrops `(ℙ¹; m)` (`m ≥ 2`) and
spindles `(ℙ¹; m₁, m₂)` (`2 ≤ m₁ < m₂`, including all Dolgachev `(p, q)` bases). -/
def IsBadSphericalOrbifold (g : ℕ) (ms : List ℕ) : Prop :=
  g = 0 ∧
    ((∃ m : ℕ, 2 ≤ m ∧ ms = [m]) ∨
     (∃ m1 m2 : ℕ, 2 ≤ m1 ∧ m1 < m2 ∧ ms = [m1, m2]))

/-- Exhaustive nonhyperbolic orbifold signatures (`χ_orb ≥ 0`). -/
def IsNonhyperbolicOrbifoldSignature (g : ℕ) (ms : List ℕ) : Prop :=
  IsGoodSphericalOrbifold g ms ∨
  IsGoodEuclideanOrbifold g ms ∨
  IsBadSphericalOrbifold g ms

/-! ### 2. Primary Hopf Contraction and Period Lattice (Section 4, Proposition 4.5) -/

/-- Kodaira normal-form primary Hopf contraction `γ(x, y) = (λ x + c y^m, μ y)`. -/
def hopfStep (lam mu c : ℂ) (m : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (lam * p.1 + c * p.2 ^ m, mu * p.2)

/-- Exact `ℤ`-iterate `γ^n(x, y)` of the primary Hopf contraction (valid for both
diagonal `c = 0` and resonant `λ = μ^m` cases when `λ, μ ≠ 0`). -/
noncomputable def hopfIter (lam mu c : ℂ) (m : ℕ) (n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (lam ^ n * p.1 + (n : ℂ) * c * (mu ^ m) ^ (n - 1) * p.2 ^ m, mu ^ n * p.2)

/-- Period lattice `Λ_μ = 2πi ℤ + (log μ) ℤ ⊂ ℂ` governing the universal cover of
`H \ C₀ = (ℂ × ℂ*) / ⟨γ⟩`. -/
noncomputable def hopfLattice (mu : ℂ) : Set ℂ :=
  { z : ℂ | ∃ k n : ℤ, z = (k : ℂ) * (2 * Real.pi * Complex.I) + (n : ℂ) * Complex.log mu }

/-! ### 3. Translation-Invariant Metric for the Concave Lattice Barrier (Section 5.2) -/

/-- Translation-invariant metric `d_E` on an additive abelian group `E`
(modeling the flat metric on the elliptic double curve `E` in Lemma 5.3). -/
structure TransInvMetric (E : Type*) [AddCommGroup E] where
  dist : E → E → ℝ
  dist_self : ∀ x, dist x x = 0
  dist_pos : ∀ x y, x ≠ y → 0 < dist x y
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  dist_add_right : ∀ x y a, dist (x + a) (y + a) = dist x y

/-! ### 4. Iterated Point Blow-Up Chains (Section 6, Theorem 2) -/

universe u

/-- Set-theoretic model of a single point blow-up `π : X → Y` at `center ∈ Y`,
hitting `center` (so `π` is surjective) and restricting to a bijection outside the
exceptional fiber `π⁻¹({center})`. -/
structure BlowupStep (X Y : Type*) where
  proj : X → Y
  center : Y
  hcenter : ∃ x : X, proj x = center
  hbij : Set.BijOn proj (proj ⁻¹' {center})ᶜ ({center} : Set Y)ᶜ

/-- Finite sequence of `m` iterated point blow-ups (possibly at infinitely near points). -/
inductive BlowupChain : ℕ → Type u → Type u → Type (u + 1)
  | nil {X : Type u} : BlowupChain 0 X X
  | cons {m : ℕ} {X Y Z : Type u} (step : BlowupStep X Y) (rest : BlowupChain m Y Z) :
      BlowupChain (m + 1) X Z

/-- Composite projection `S_m → S_0` of an `m`-step iterated blow-up chain. -/
def BlowupChain.totalProj : ∀ {m : ℕ} {X Y : Type u}, BlowupChain m X Y → X → Y
  | _, _, _, .nil => id
  | _, _, _, .cons step rest => rest.totalProj ∘ step.proj

/-- Total exceptional locus `E_total ⊂ S_m` (union of total transforms of all exceptional
fibers along the chain). -/
def BlowupChain.totalExceptional : ∀ {m : ℕ} {X Y : Type u}, BlowupChain m X Y → Set X
  | _, _, _, .nil => ∅
  | _, _, _, .cons step rest => step.proj ⁻¹' (rest.totalExceptional ∪ {step.center})

/-- Image `F = π(E_total) ⊂ S_0` of the total exceptional locus in the base surface. -/
def BlowupChain.exceptionalImage {m : ℕ} {X Y : Type u} (c : BlowupChain m X Y) : Set Y :=
  c.totalProj '' c.totalExceptional

/-! ### 5. `SL₂(ℤ)` Monodromy, Symplectic Transvections, and Virtual Abelianness (Appendix A.2) -/

/-- Standard symplectic pairing `⟨w, v⟩ = w₁ v₂ - w₂ v₁` on `ℤ²`. -/
def sympForm2 (w v : ℤ × ℤ) : ℤ :=
  w.1 * v.2 - w.2 * v.1

/-- Primitivity of a lattice vector `v ∈ ℤ²`: `gcd(v₁, v₂) = 1`. -/
def IsPrimitive2 (v : ℤ × ℤ) : Prop :=
  Int.gcd v.1 v.2 = 1

/-- Symplectic transvection (Dehn twist) matrix `T(w) = w + b ⟨w, v⟩ v` on `ℤ²`. -/
def transvection2 (v : ℤ × ℤ) (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1 + b * v.1 * v.2, -(b * v.1 * v.1);
     b * v.2 * v.2,     1 - b * v.1 * v.2]

/-- A matrix `A ∈ SL₂(ℤ)` stabilizes the rank-`1` line `ℤ v₀` (`A v₀ = ± v₀`). -/
def StabilizesLine2 (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v0 : ℤ × ℤ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ A.1.mulVec ![v0.1, v0.2] = s • ![v0.1, v0.2]

/-- A group `G` is virtually abelian if it admits a finite-index abelian subgroup. -/
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

/-! ### 6. Enriques--Kodaira Minimal-Model Taxonomy (Theorems 3 & 4) -/

/-- Kodaira dimension of a connected compact complex surface. -/
inductive KodairaDim
  | negInf
  | zero
  | one
  | two
  deriving DecidableEq, Repr

/-- Predicate `κ(S) ≤ 1` (not of general type). -/
def KodairaDim.leOne : KodairaDim → Prop
  | .two => False
  | _ => True

/-- Enriques--Kodaira minimal-model classes of connected compact complex surfaces
(`inoueOrKato` denotes Inoue, Inoue--Hirzebruch, and intermediate Kato surfaces,
excluding minimal Enoki surfaces; `ruledHigherGenus g` carries `g ≥ 2` and
`properlyElliptic g ms kahler` carries sorted multiplicities `ms` with all entries `≥ 2`
via `SurfaceClassificationInput.hcls_valid`). -/
inductive MinimalSurfaceClass
  | rational
  | ruledElliptic
  | ruledHigherGenus (g : ℕ)
  | hopf
  | enoki
  | inoueOrKato
  | torus
  | bielliptic
  | kodaira
  | k3
  | enriques
  | properlyElliptic (g : ℕ) (ms : List ℕ) (kahler : Bool)
  | generalType
  deriving DecidableEq, Repr

/-- Kodaira dimension of each minimal surface class. -/
def MinimalSurfaceClass.kodairaDim : MinimalSurfaceClass → KodairaDim
  | .rational => .negInf
  | .ruledElliptic => .negInf
  | .ruledHigherGenus _ => .negInf
  | .hopf => .negInf
  | .enoki => .negInf
  | .inoueOrKato => .negInf
  | .torus => .zero
  | .bielliptic => .zero
  | .kodaira => .zero
  | .k3 => .zero
  | .enriques => .zero
  | .properlyElliptic _ _ _ => .one
  | .generalType => .two

/-- Whether a minimal surface class is Kähler (`b₁` even). -/
def MinimalSurfaceClass.isKahler : MinimalSurfaceClass → Prop
  | .rational => True
  | .ruledElliptic => True
  | .ruledHigherGenus _ => True
  | .hopf => False
  | .enoki => False
  | .inoueOrKato => False
  | .torus => True
  | .bielliptic => True
  | .kodaira => False
  | .k3 => True
  | .enriques => True
  | .properlyElliptic _ _ k => k = true
  | .generalType => True

/-- The exact Oka / Oka-1 minimal-model classes of Theorem 3. -/
def MinimalSurfaceClass.isOkaClass : MinimalSurfaceClass → Prop
  | .rational => True
  | .ruledElliptic => True
  | .ruledHigherGenus _ => False
  | .hopf => True
  | .enoki => True
  | .inoueOrKato => False
  | .torus => True
  | .bielliptic => True
  | .kodaira => True
  | .k3 => True
  | .enriques => True
  | .properlyElliptic g ms _ => IsNonhyperbolicOrbifoldSignature g ms
  | .generalType => False

end OkaSurfaces
