/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OkaSurfaces.Defs.Core
public import OkaSurfaces.Defs.Inputs
import OkaSurfaces.Engines.OrbifoldAndStein
import OkaSurfaces.Engines.HopfAndK3Barrier
import OkaSurfaces.Engines.BlowupAndJet
import OkaSurfaces.Engines.Monodromy
import OkaSurfaces.Headlines.MainTheorems

/-!
# Public Statements for Compact Complex Oka Surfaces

All 18 mapped supporting declarations (`10` unconditional pure-Mathlib engines,
`4` non-vacuity consistency witnesses, and `4` conditional headline applications).
-/

@[expose] public section

namespace OkaSurfaces

universe u

open scoped BigOperators Matrix

/-! ### Part 1: Ten Unconditional Pure-Mathlib Engines -/

/-- Section 3 & Theorem 3(4) (Complete classification of nonhyperbolic 1D complex
orbifolds): for any genus `g` and sorted list of fiber multiplicities `ms` (`≥ 2`),
`χ_orb(g, ms) ≥ 0` holds iff `(g, ms)` is one of the 12 genus-zero patterns (6 good
spherical, 4 Euclidean, 2 bad spherical) plus the unmarked torus (`g = 1, ms = []`);
the sign of `χ_orb` separates Euclidean (`= 0`) from good/bad spherical (`> 0`); the
three classes are pairwise disjoint; and any bad spindle `(m₁, m₂)` reduces via
`d = gcd(m₁, m₂)` to coprime `(m₁/d, m₂/d)`. -/
theorem orbifold_nonhyperbolic_classification :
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
      d * (m1 / d) = m1 ∧ d * (m2 / d) = m2 ∧ m1 / d < m2 / d) :=
  orbifold_nonhyperbolic_classification_proof

/-- Proposition 2.1 (Unified Stein-Fibration Puncture Lemma — avoidance and chain-rule
Jacobian): (1) on any target `U` with projection `π`, composing `Φ` with
`(z, w) ↦ (z, g(z) + h(z) w)` avoids the puncture set `Ftilde` identically while
preserving `(z₀, 0) ↦ Φ(z₀, w₀)`; (2) in local coordinates `ℂ × ℂ`, the composite map
has an invertible Fréchet derivative `dΨ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)` at `(z₀, 0)` given
explicitly by `dΨ (u, v) = dΦ (u, g' * u + h z₀ * v)`. -/
theorem stein_puncture_avoidance_and_jacobian :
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
        ∀ u v : ℂ, dΨ (u, v) = dΦ (u, g' * u + h z0 * v)) :=
  stein_puncture_avoidance_and_jacobian_proof

/-- Lemma 3.1 & Appendix A.2 (Unramified orbifold base-change branch factorization
and integer adjunction consequence): (1) exact `m`-branch root-of-unity factorization
`w^m - v^m g^m = ∏_{j=0}^{m-1} (w - ζ_m^j v g)` with pairwise distinct branches for
`v * g ≠ 0`; (2) exact `d`-branch factorization for bad-spindle gcd reduction
`w^d - v^d g^{d k} = ∏_{j=0}^{d-1} (w - ζ_d^j v g^k)`; (3) integer adjunction consequence
(`2 * 0 - 2 = K_{S'} · E + E²`, `K_{S'} · E = 0`) forcing `E² = -2 ≠ -1`. -/
theorem orbifold_base_change_factorization_and_adjunction :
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
      (2 * (0 : ℤ) - 2 = KS'_dot_E + E_sq) → E_sq = -2 ∧ E_sq ≠ -1) :=
  orbifold_base_change_factorization_and_adjunction_proof

/-- Proposition 4.5 (Primary Hopf surface covering discreteness and fiber finiteness):
for every diagonal (`c = 0`) or resonant (`λ = μ^m`) primary Hopf contraction
`γ(x, y) = (λ x + c y^m, μ y)` with `0 < |λ| ≤ |μ| < 1` and `m ≥ 1`:
(1) `hopfIter` is an exact `ℤ`-action extending `hopfStep` and preserving `{y = 0}`;
(2) the period lattice `Λ_μ = 2πi ℤ + (log μ) ℤ` has uniform separation
`min(|log |μ||, 2π) > 0`; (3) for every finite `F_U ⊂ ℂ × ℂ*`, the projection
`D = π₁(ϖ⁻¹(F_U))` is closed and discrete in `ℂ`, and every fiber `ϖ⁻¹(F_U) ∩ ({d} × ℂ)`
is finite of cardinality at most `|F_U|`. -/
theorem hopf_covering_discreteness_and_fiber_finiteness
    (lam mu c : ℂ) (m : ℕ)
    (hlam_pos : 0 < ‖lam‖) (hlam_le : ‖lam‖ ≤ ‖mu‖) (hmu_lt : ‖mu‖ < 1)
    (hm : 1 ≤ m) (hres : c = 0 ∨ lam = mu ^ m) :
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
        { w : ℂ | (d, w) ∈ Ftilde }.ncard ≤ FU.card)) :=
  hopf_covering_discreteness_and_fiber_finiteness_proof lam mu c m hlam_pos hlam_le hmu_lt hm hres

/-- Lemma 5.3 & Sections 5.2.3--5.2.4 (Concave lattice barrier, inductive sewing margin
renewal, and neck-disc tilt avoidance): (1) on any additive abelian group `E` with a
translation-invariant metric `d_E` and `ℤ`-independent moves `u, v`, every finite
`P₀ ⊂ E` extends to a finite lattice-rectangle set `D ⊃ P₀` with radii `r(q) ≥ 2` such
that for all small `ε > 0`, every `x ∈ K` and `e ∈ {u, v}` has at least one move `x ± e`
clearing every `q ∈ D` by `ε(r(q) + 1/2)`; (2) recentering error `C₁ η < ε/4` renews
the `ε/8` margin without error accumulation; (3) in a normal-crossing neck chart
`(|U(x)|, |α/U(x)| < λ d / 2)` with center `(Ux, tx) ∉ F`, there exists a tilt `|δ| < |U(x)| / (2 R_disc)` keeping
`|U(t)|, |α/U(t)| < λ d` and avoiding any finite puncture set `F` throughout the closed
disc `|t - t(x)| ≤ R_disc`. -/
theorem concave_lattice_barrier_and_sewing_margin :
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
          Ut ≠ 0 ∧ ‖Ut‖ < lam * d ∧ ‖α / Ut‖ < lam * d ∧ (Ut, t) ∉ F) :=
  concave_lattice_barrier_and_sewing_margin_proof

/-- Section 5.3 (Action-torus three-cycle safety and conserved-action margin):
(1) for any additive abelian group `A`, all three pairs from `{x₁, x₂, x₁ + x₂}` are
bijective automorphisms of `A × A`; (2) if `(h₁, h₂) : B → A × A` has finite fibers and
`F₁, F₂, F₃ ⊂ A` are finite, then the set of `b ∈ B` failing at least two of the three
avoidance conditions is finite; (3) exact seam action conservation keeps every recentered
nominal value at distance `> 3ℓ/4 > ℓ/4` from `F*`. -/
theorem action_torus_three_cycle_safety :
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
      ∀ f ∈ Fstar, 3 * ℓ / 4 < dist aNom f ∧ ℓ / 4 < dist aNom f) :=
  action_torus_three_cycle_safety_proof

/-- Section 6, Theorem 2 Steps 1--2 (Iterated point blow-up exceptional induction):
for any `m`-step iterated point blow-up chain `c : BlowupChain m X Y`, the image
`F = π(E_total) ⊂ Y` is finite with `|F| ≤ m`, `E_total = π⁻¹(F)`, `π` restricts to a
bijection `X \ E_total ≃ Y \ F`, and for any finite `F_S ⊂ X`, `F₀ = F ∪ π(F_S)` is
finite with `π` restricting to a bijection `(X \ F_S) \ Z ≃ Y \ F₀`. -/
theorem iterated_blowup_exceptional_induction :
    ∀ {m : ℕ} {X Y : Type u} (c : BlowupChain m X Y),
      c.exceptionalImage.Finite ∧
      c.exceptionalImage.ncard ≤ m ∧
      c.totalExceptional = c.totalProj ⁻¹' c.exceptionalImage ∧
      Set.BijOn c.totalProj c.totalExceptionalᶜ c.exceptionalImageᶜ ∧
      ∀ F_S : Set X, F_S.Finite →
        let F0 : Set Y := c.exceptionalImage ∪ c.totalProj '' F_S
        let Z : Set X := (c.totalExceptional ∪ c.totalProj ⁻¹' (c.totalProj '' F_S)) \ F_S
        F0.Finite ∧ Set.BijOn c.totalProj (F_Sᶜ \ Z) F0ᶜ :=
  iterated_blowup_exceptional_induction_proof

/-- Appendix A.2 Part 1 (`SL₂(ℤ)` rank-`1` stabilizer abelianness and Dehn-twist
commutator obstruction): (1) every symplectic transvection `transvection2 v b` has
determinant `1`, is invariant under `v ↦ -v`, and satisfies `T_v(b₁) T_v(b₂) = T_v(b₁ + b₂)`;
(2) every primitive `v₀ ∈ ℤ²` is the first column of some `P ∈ SL₂(ℤ)`; (3) any two
`A, B ∈ SL₂(ℤ)` stabilizing `ℤ v₀` commute; (4) no nonempty product of positive Dehn
twists along `± v₀` can equal `[A, B]⁻¹` for `A, B` stabilizing `ℤ v₀`. -/
theorem sl2z_stabilizer_abelian_and_dehn_obstruction :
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
            ((A * B * A⁻¹ * B⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) :=
  sl2z_stabilizer_abelian_and_dehn_obstruction_proof

/-- Appendix A.2 Part 2 (Group-theoretic monodromy engine for virtual abelianness):
(1) coprime spindle orbifold relations `a^{m₁} = b^{m₂} = a b = 1` force `a = b = 1`;
(2) any subgroup `H ≤ ℤ²` containing two vectors with nonzero symplectic pairing has
finite index in `ℤ²`; (3) any group `G` admitting a surjection `G →* Multiplicative (ℤ × ℤ)`
with finite abelian kernel is virtually abelian; (4) no group with a finite-index subgroup
surjecting onto a group containing `FreeGroup (Fin 2)` is virtually abelian. -/
theorem elliptic_monodromy_virtually_abelian :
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
      ¬ IsVirtuallyAbelian G) :=
  elliptic_monodromy_virtually_abelian_proof

/-- Proposition 7.1 (Abstract jet-interpolation vanishing contradiction):
if a map `P` on jets is nonzero on some jet `j₀` at `x₀` yet vanishes on `jetAt0 F`
for every curve `F`, then surjectivity of `jetAt0` (jet interpolation) fails.
The analytic Oka-1 and Demailly bridges remain outside Lean. -/
theorem gen_type_jet_vanishing_contradiction
    {X Curve : Type*} {Jet : X → Type*}
    (jetAt0 : Curve → Σ x : X, Jet x)
    (P : (Σ x : X, Jet x) → ℂ)
    (hnonzero : ∃ (x0 : X) (j0 : Jet x0), P ⟨x0, j0⟩ ≠ 0)
    (hvanish : ∀ F : Curve, P (jetAt0 F) = 0) :
    ¬ (∀ (x0 : X) (j0 : Jet x0), ∃ F : Curve, jetAt0 F = ⟨x0, j0⟩) :=
  gen_type_jet_vanishing_contradiction_proof jetAt0 P hnonzero hvanish

/-! ### Part 2: Four Non-Vacuity Consistency Witnesses -/

/-- Non-vacuity consistency witness inhabiting `OkaAnalyticFramework`. -/
theorem nv_oka_analytic_framework : Nonempty OkaAnalyticFramework :=
  nv_oka_analytic_framework_proof

/-- Non-vacuity consistency witness inhabiting `EllipticPunctureInput`. -/
theorem nv_elliptic_puncture_input : Nonempty EllipticPunctureInput :=
  nv_elliptic_puncture_input_proof

/-- Non-vacuity consistency witness inhabiting `MinimalPunctureInput`. -/
theorem nv_minimal_puncture_input : Nonempty MinimalPunctureInput :=
  nv_minimal_puncture_input_proof

/-- Non-vacuity consistency witness inhabiting `SurfaceClassificationInput`. -/
theorem nv_surface_classification_input : Nonempty SurfaceClassificationInput :=
  nv_surface_classification_input_proof

/-! ### Part 3: Four Conditional Headline Applications (Theorems 1--4) -/

/-- Theorem 1 (Special elliptic surfaces and their finite punctures, conditional on
`EllipticPunctureInput`): every minimal elliptic surface with `χ_orb(C, Δ) ≥ 0`
(good spherical, good Euclidean, or bad spherical such as Dolgachev surfaces) has Oka
complement `S \ F` for every finite subset `F ⊂ S`. -/
theorem thm_1_special_elliptic_punctures
    (I : EllipticPunctureInput) (E : I.EllSurf)
    (hχ : 0 ≤ orbifoldEulerChar (I.baseGenus E) (I.mults E))
    (Fset : Set (I.F.Pts (I.toSurf E))) (hF : Fset.Finite) :
    I.F.IsOka (I.F.puncture (I.toSurf E) Fset) :=
  thm_1_special_elliptic_punctures_proof I E hχ Fset hF

/-- Theorem 2 (Finite punctures, arbitrary iterated blow-ups, and complete bimeromorphic
invariance, conditional on `MinimalPunctureInput`):
(1) every compact Oka surface `S` has Oka complement `S \ F` for every finite `F`;
(2) every finite sequence of iterated point blow-ups of a compact Oka surface is Oka;
(3) bimeromorphically equivalent compact complex surfaces satisfy `S₁` Oka `↔` `S₂` Oka. -/
theorem thm_2_punctures_blowups_bimeromorphic
    (I : MinimalPunctureInput) :
    (∀ S : I.F.Surf, I.F.IsCompact S → I.F.IsOka S →
      ∀ F_S : Set (I.F.Pts S), F_S.Finite → I.F.IsOka (I.F.puncture S F_S)) ∧
    (∀ (S S_tilde : I.F.Surf) (m : ℕ), I.F.IsCompact S → I.F.IsOka S →
      I.HasBlowupChain m S_tilde S → I.F.IsOka S_tilde) ∧
    (∀ S1 S2 : I.F.Surf, I.F.IsCompact S1 → I.F.IsCompact S2 →
      I.IsBimeromorphic S1 S2 → (I.F.IsOka S1 ↔ I.F.IsOka S2)) :=
  thm_2_punctures_blowups_bimeromorphic_proof I

/-- Theorem 3 (Complete Enriques--Kodaira Oka classification and all-surface Oka-1
equivalence, conditional on `SurfaceClassificationInput`): for every connected compact
complex surface `S` with minimal model `S₀`, `S` is Oka iff `S` is Oka-1 iff `S₀` belongs
to the exact Oka classes (including the 12 genus-zero patterns plus the unmarked torus),
and for properly elliptic surfaces this is equivalent to `χ_orb(C, Δ) ≥ 0`. -/
theorem thm_3_complete_enriques_kodaira_classification
    (I : SurfaceClassificationInput) (S : I.M.F.Surf) (hS : I.M.F.IsCompact S) :
    (I.M.F.IsOka S ↔ I.M.F.IsOka1 S) ∧
    (I.M.F.IsOka S ↔ (I.cls (I.minimalModel S)).isOkaClass) ∧
    (∀ g ms k, I.cls S = .properlyElliptic g ms k →
      (I.M.F.IsOka S ↔ 0 ≤ orbifoldEulerChar g ms)) :=
  thm_3_complete_enriques_kodaira_classification_proof I S hS

/-- Theorem 4 (Six-way Kähler equivalence, smooth diffeomorphism and deformation
invariance, and sharp boundary contrasts, conditional on `SurfaceClassificationInput`):
(1) on every connected compact Kähler surface `S`, Oka, Oka-1, strong `ℂ²`-dominability,
`ℂ²`-dominability, Campana specialness, and `(κ(S) ≤ 1 ∧ π₁(S) virtually abelian)` are
all equivalent; (2) diffeomorphic compact Kähler surfaces share the Oka property, and
in every proper Kähler family over a connected base one Oka fiber forces every fiber Oka;
(3) sharp homeomorphism (Barlow vs. rational) and non-Kähler (Enoki vs. Kato) boundaries
both separate Oka from non-Oka. -/
theorem thm_4_kahler_six_way_and_invariance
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
      I.M.F.IsOka (X b0) ∧ ¬ I.M.F.IsOka (X b1)) :=
  thm_4_kahler_six_way_and_invariance_proof I

end OkaSurfaces
