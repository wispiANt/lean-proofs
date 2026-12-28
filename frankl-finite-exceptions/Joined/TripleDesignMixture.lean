module

public import Joined.TrialDesignMixture

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_design_mixture {Ω : Type*} (s : Finset Ω) (mass moment goal : Ω → ℝ)
    (μ : Ω → ℤ → ℝ) (l h : ℤ) (P B W M : ℝ) (hp : 1 ≤ P) (hw : 0 ≤ W) (hm : 1 ≤ M)
    (hw₀ : ∀ o ∈ s, 0 ≤ mass o) (hu : ∑ o ∈ s, mass o = 1)
    (hb : ∑ o ∈ s, mass o * moment o ≤ B*P^16)
    (hd : ∀ o ∈ s, (∀ i, 0 ≤ μ o i) ∧ (∑ i ∈ Icc l h, μ o i) = 1 ∧
      (∑ i ∈ Icc l h, μ o i * (i.natAbs:ℝ)^16) ≤ M*(P^16+moment o) ∧
      goal o - W*(1+moment o/P^16) ≤ ∑ i ∈ Icc l h, μ o i * (i:ℝ)) :
    let ν (i) := ∑ o ∈ s, mass o * μ o i
    (∀ i, 0 ≤ ν i) ∧ (∑ i ∈ Icc l h, ν i) = 1 ∧
    (∑ i ∈ Icc l h, ν i * (i.natAbs:ℝ)^16) ≤ M*(1+B)*P^16 ∧
    (∑ o ∈ s, mass o * goal o) - W*(1+B) ≤ ∑ i ∈ Icc l h, ν i * (i:ℝ) := by
  intro ν
  have hP : 0 < P := by linarith
  have he (f : ℤ → ℝ) : (∑ i ∈ Icc l h, ν i * f i) =
      ∑ o ∈ s, mass o * ∑ i ∈ Icc l h, μ o i * f i := by
    simp only [ν,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  refine ⟨fun i => sum_nonneg fun o ho => mul_nonneg (hw₀ o ho) ((hd o ho).1 i),?_,?_,?_⟩
  · unfold ν
    rw [sum_comm]
    exact (sum_congr rfl fun o ho => by rw [← mul_sum,(hd o ho).2.1,mul_one]).trans hu
  · rw [he (fun i => (i.natAbs:ℝ)^16)]
    calc
      _ ≤ ∑ o ∈ s, M*(mass o*P^16+mass o*moment o) := by
        apply sum_le_sum
        intro o ho
        refine (mul_le_mul_of_nonneg_left (hd o ho).2.2.1 (hw₀ o ho)).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← sum_mul,hu,mul_assoc,add_mul]
        gcongr
  · rw [he (fun i => (i:ℝ))]
    have h₁ := (div_le_iff₀ (by positivity : 0 < P^16)).mpr hb
    calc
      _ ≤ ∑ o ∈ s, (mass o*goal o-W*(mass o+mass o*moment o/P^16)) := by
        rw [sum_sub_distrib,← mul_sum,sum_add_distrib,hu,← sum_div]
        gcongr
      _ ≤ _ := by
        apply sum_le_sum
        intro o ho
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd o ho).2.2.2 (hw₀ o ho))
        exact le_of_eq (by ring)

end Window.Pairs
