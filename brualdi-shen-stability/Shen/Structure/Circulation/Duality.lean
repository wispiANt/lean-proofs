module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical

/-- Finite linear systems have a solution bounded by B on every variable
exactly when no multiplier detects an obstruction. Only the useful direction. -/
theorem box_solution {E K : Type} [Fintype E] [Fintype K] (a : K → E → ℝ) (b : K → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f : K → ℝ, ∑ k, b k * f k ≤ B * ∑ e, |∑ k, a k e * f k|) :
    ∃ y : E → ℝ, (∀ e, |y e| ≤ B) ∧ ∀ k, ∑ e, a k e * y e = b k := by
  let T : (E → ℝ) →ₗ[ℝ] (K → ℝ) :=
    { toFun := fun y k => ∑ e, a k e * y e
      map_add' := by intro y z; funext k; simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro t y; funext k
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun e _ => by ring }
  let Q : Set (E → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-B) B
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have cQ : Convex ℝ Q := convex_pi fun _ _ => convex_Icc _ _
  by_cases hb : b ∈ T '' Q
  · obtain ⟨y,hy,rfl⟩ := hb
    exact ⟨y,fun e => abs_le.mpr (hy e (Set.mem_univ e)),fun _ => rfl⟩
  exfalso
  obtain ⟨f,u,h1,h2⟩ := geometric_hahn_banach_closed_point (cQ.linear_image T)
    (hQ.image hT).isClosed hb
  let g : K → ℝ := fun k => f (Pi.single k 1)
  have hf (v : K → ℝ) : f v = ∑ k, v k * g k := by
    conv_lhs => rw [← univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    have : (Pi.single k (v k) : K → ℝ) = v k • Pi.single k 1 := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [this,map_smul,smul_eq_mul]
  let s : E → ℝ := fun e => ∑ k, a k e * g k
  let y : E → ℝ := fun e => if 0 ≤ s e then B else -B
  have hy : y ∈ Q := by
    intro e _
    simp only [y]
    split <;> constructor <;> linarith
  have h3 := h1 _ ⟨y,hy,rfl⟩
  rw [hf] at h3 h2
  have e : ∑ k, T y k * g k = B * ∑ e, |s e| := by
    change ∑ k, (∑ e, a k e * y e) * g k = _
    simp only [sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have : ∑ k, a k e * y e * g k = y e * s e := by
      simp only [s,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [this]
    simp only [y]
    split
    · rename_i t; rw [abs_of_nonneg t]
    · rename_i t; rw [abs_of_neg (not_le.mp t)]; ring
  rw [e] at h3
  linarith [h g]

end BrualdiShen.Crossing
