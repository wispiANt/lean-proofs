module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Copied from `Bunger/Alternative.lean` in our Bünger row-norm package. Only the namespace changed. -/

-- Brouwer and separation use simplices as subsets of the ambient vector space.
set_option linter.deprecated false
open Finset Matrix
noncomputable section
namespace Zhang113

variable {I J : Type} [Fintype I] [Fintype J]

/-- Strict alternative obtained by separating the image from the simplex. -/
theorem alternative (L : (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (h : ∀ x, (∀ i, 0 ≤ L x i) → x = 0) :
    ∃ a : J → ℝ, (∀ i, 0 < a i) ∧ ∀ x, ∑ i, a i * L x i = 0 := by
  classical
  have hd : Disjoint (LinearMap.range L : Set (J → ℝ)) (stdSimplex ℝ J) := by
    exact Set.disjoint_left.mpr fun y ⟨x, hx⟩ hy ↦ by
      subst y
      have e := hy.2
      simp [h x hy.1] at e
  obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_closed_compact
    (LinearMap.range L).convex (LinearMap.range L).closed_of_finiteDimensional
    (convex_stdSimplex ℝ J) (isCompact_stdSimplex ℝ J) hd
  refine ⟨fun i ↦ f (Pi.single i 1), fun i ↦ ?_, fun x ↦ ?_⟩
  · have h0 := hu 0 (Submodule.zero_mem _)
    rw [map_zero] at h0
    exact h0.trans (huv.trans (hv _ (by simp [stdSimplex, Pi.single_apply, apply_ite])))
  · have e : L x = ∑ i, L x i • (Pi.single i (1 : ℝ) : J → ℝ) := by
      ext i
      simp [Pi.single_apply]
    have hf : f (L x) = 0 := by
      by_contra hn
      have hu' := hu _ ((LinearMap.range L).smul_mem (u / f (L x))
        (show L x ∈ LinearMap.range L from ⟨x, rfl⟩))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hu'
      exact lt_irrefl _ hu'
    rw [e, map_sum] at hf
    simpa [mul_comm] using hf

def Weak (A : Matrix I I ℝ) := ∃ x : I → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i|

def sign (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

omit [Fintype I] in
@[simp] lemma sign_sq (s : I → Bool) (i : I) : sign s i * sign s i = 1 := by
  unfold sign
  split <;> simp

theorem dual (A : Matrix I I ℝ) (h : ¬ Weak A) (s : I → Bool) :
    ∃ z : I → ℝ, (∀ i, 0 < z i) ∧ ∀ j, |∑ i, z i * sign s i * A i j| < z j := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (I × Bool → ℝ) :=
    { toFun := fun x p ↦ sign s p.1 * (A *ᵥ x) p.1 + (if p.2 then x p.1 else -x p.1)
      map_add' := by
        intros
        ext ⟨i,b⟩
        cases b <;> simp [mulVec_add, mul_add] <;> ring
      map_smul' := by
        intros
        ext ⟨i,b⟩
        cases b <;> simp [mulVec_smul, mul_add] <;> ring }
  have hh : ∀ x, (∀ i, 0 ≤ L x i) → x = 0 := by
    intro x hx
    by_contra hn
    apply h
    refine ⟨x, hn, fun i ↦ ?_⟩
    have h₁ := hx (i,true)
    have h₂ := hx (i,false)
    simp [L, sign] at h₁ h₂
    cases hi : s i <;> simp [hi] at h₁ h₂ <;>
      apply abs_le.mpr <;> constructor <;>
      linarith [le_abs_self ((A *ᵥ x) i), neg_le_abs ((A *ᵥ x) i)]
  obtain ⟨a, ha, he⟩ := alternative L hh
  refine ⟨fun i ↦ a (i,true) + a (i,false), fun i ↦ add_pos (ha _) (ha _), fun j ↦ ?_⟩
  have e := he (Pi.single j 1)
  rw [Fintype.sum_prod_type] at e
  have eq : (∑ i, (a (i,true) + a (i,false)) * sign s i * A i j) +
      (a (j,true) - a (j,false)) = 0 := by
    rw [← e, show a (j,true) - a (j,false) =
      ∑ i, (a (i,true) - a (i,false)) * (Pi.single j (1 : ℝ) : I → ℝ) i by
        simp [Pi.single_apply], ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [L, mulVec_single]
    ring
  exact abs_lt.mpr ⟨by linarith [ha (j,false)], by linarith [ha (j,true)]⟩

end Zhang113
