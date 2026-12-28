module

public import Joined.DesignationUniformMgf

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def DesignationLaw {Ω α : Type*} [DecidableEq α] (out : Finset Ω) (p : Ω → ℝ)
    (X : Ω → Finset α) (M : Finset α) (n k : ℕ) (w : α → ℝ) : Prop :=
  ∀ F : Finset α → ℝ, (∑ o ∈ out, p o * F (X o)) =
    wmean M w n (fun A => smean (M \ A) k (fun D => F (A ∪ D)))

theorem designation_law_exp {Ω α : Type*} [DecidableEq α] (out : Finset Ω) (p : Ω → ℝ)
    (X : Ω → Finset α) (M : Finset α) (n k : ℕ) (w : α → ℝ)
    (hlaw : DesignationLaw out p X M n k w) (z : α → ℝ) (s a : ℝ) :
    (∑ o ∈ out, p o * Real.exp (s * ∑ x ∈ X o, z x)) =
      Real.exp (s * ((n:ℝ)+k) * a) *
        wmean M w n (fun A => Real.exp (s * ∑ x ∈ A, (z x-a)) *
          smean (M \ A) k (fun D => Real.exp (s * ∑ x ∈ D, (z x-a)))) := by
  rw [hlaw (fun T => Real.exp (s * ∑ x ∈ T, z x))]
  unfold wmean
  rw [← mul_div_assoc,mul_sum]
  refine congrArg (· / es M w n) (sum_congr rfl fun A hA => ?_)
  rw [mul_left_comm]
  refine congrArg ((∏ x ∈ A, w x) * ·) ?_
  unfold smean
  dsimp only
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun D hD => ?_
  obtain ⟨_,ha⟩ := mem_powersetCard.mp hA
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hD
  have hd : Disjoint A D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hs hy)).2 hx
  rw [sum_union hd,← Real.exp_add,← Real.exp_add,sum_sub_distrib,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ha,hk]
  congr 1
  ring

end Window.Pairs
