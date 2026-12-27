module

/-
Definitions for the statement of the Kato square root theorem on `ℝⁿ`.
Source: P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, Ann. of Math. 156 (2002),
633-654, (1.1), (1.2) and Theorem 1.4. This file imports only Mathlib.
-/
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Matrix

noncomputable section

namespace Kato

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `L²(ℝⁿ; ℂ)` with Lebesgue measure. -/
abbrev L2 (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (E n))

/-- `L²(ℝⁿ; ℂⁿ)` with Lebesgue measure and the Euclidean norm on `ℂⁿ`. -/
abbrev L2V (n : ℕ) : Type := Lp (EuclideanSpace ℂ (Fin n)) 2 (volume : Measure (E n))

/-- `G ∈ L²(ℝⁿ; ℂⁿ)` is the weak gradient of `u ∈ L²(ℝⁿ; ℂ)`: `∫ u ∂ᵢφ = -∫ Gᵢ φ` for all real
test functions `φ` and all `i`. -/
def IsWeakGradient {n : ℕ} (u : L2 n) (G : L2V n) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin n,
    ∫ x, u x * ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) = -∫ x, G x i * ((φ x : ℝ) : ℂ)

/-- The Sobolev space `H¹(ℝⁿ)` as a subset of `L²(ℝⁿ; ℂ)`. -/
def H1 (n : ℕ) : Set (L2 n) := {u | ∃ G : L2V n, IsWeakGradient u G}

/-- The ellipticity condition (1.1) for a measurable field `A` of complex matrices:
`λ|ξ|² ≤ Re Aξ·ξ*` and `|Aξ·ζ*| ≤ Λ|ξ||ζ|` for almost every `x`. -/
structure IsElliptic {n : ℕ} (lam Lam : ℝ) (A : E n → Matrix (Fin n) (Fin n) ℂ) : Prop where
  measurable : ∀ i j, AEStronglyMeasurable (fun x => A x i j) volume
  lower : ∀ᵐ x, ∀ ξ : EuclideanSpace ℂ (Fin n),
    lam * ‖ξ‖ ^ 2 ≤ (∑ i, (A x *ᵥ ξ.ofLp) i * conj (ξ i)).re
  upper : ∀ᵐ x, ∀ ξ ζ : EuclideanSpace ℂ (Fin n),
    ‖∑ i, (A x *ᵥ ξ.ofLp) i * conj (ζ i)‖ ≤ Lam * ‖ξ‖ * ‖ζ‖

/-- `T` is maximal accretive: `Re ⟨Tx, x⟩ ≥ 0` on its domain, and `T + 1` maps its domain onto the
space. (Kato, V.3.10: "m-accretive".) -/
def IsMaxAccretive {n : ℕ} (T : L2 n →ₗ.[ℂ] L2 n) : Prop :=
  (∀ x : T.domain, 0 ≤ (⟪(x : L2 n), T x⟫_ℂ).re) ∧ ∀ y : L2 n, ∃ x : T.domain, T x + (x : L2 n) = y

/-- `L` is the operator `-div A∇`: it is maximal accretive, its domain lies in `H¹`, and
`⟨Lu, v⟩ = ∫ A∇u · conj ∇v` for `u ∈ D(L)` and `v ∈ H¹`. (`⟪v, Lu⟫_ℂ` is `∫ (Lu) conj v`.) -/
def IsDivFormOperator {n : ℕ} (A : E n → Matrix (Fin n) (Fin n) ℂ) (L : L2 n →ₗ.[ℂ] L2 n) : Prop :=
  IsMaxAccretive L ∧ ∀ u : L.domain, ∃ G : L2V n, IsWeakGradient (u : L2 n) G ∧
    ∀ (v : L2 n) (Gv : L2V n), IsWeakGradient v Gv →
      ⟪v, L u⟫_ℂ = ∫ x, ∑ i, (A x *ᵥ (G x).ofLp) i * conj (Gv x i)

/-- `R` is the square root of `L`: it is maximal accretive and `R² = L`, domains included. -/
def IsSqrt {n : ℕ} (R L : L2 n →ₗ.[ℂ] L2 n) : Prop :=
  IsMaxAccretive R ∧ ∀ x y : L2 n, (x, y) ∈ L.graph ↔ ∃ z, (x, z) ∈ R.graph ∧ (z, y) ∈ R.graph

/-- **The Kato square root theorem** (AHLMT, Theorem 1.4), as a proposition. `C` is chosen after
`n, λ, Λ` and before `A`. -/
def KatoStatement : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n) (lam Lam : ℝ) (_ : 0 < lam) (_ : lam ≤ Lam),
    ∃ C : ℝ, 0 < C ∧ ∀ A : E n → Matrix (Fin n) (Fin n) ℂ, IsElliptic lam Lam A →
      (∃! L, IsDivFormOperator A L) ∧ ∀ L, IsDivFormOperator A L →
        (∃! R, IsSqrt R L) ∧ ∀ R, IsSqrt R L →
          (R.domain : Set (L2 n)) = H1 n ∧
          ∀ (u : R.domain) (G : L2V n), IsWeakGradient (u : L2 n) G →
            C⁻¹ * ‖G‖ ≤ ‖R u‖ ∧ ‖R u‖ ≤ C * ‖G‖

end Kato


/-- The Kato square root theorem (AHLMT 2002, Theorem 1.4). Deliberate target stub. -/
theorem Kato.kato_square_root : Kato.KatoStatement := by
  sorry
