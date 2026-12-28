module

public import Joined.NodeDesignationData

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_marked_design {n r g M a b : ℕ}
    (hr : 0 < r) (hg : 96 ≤ g) (hm : a ≤ r) (hM : 20*M ≤ g) (hn : 19*(r*g) ≤ 20*n)
    (α S C β : ℝ) (ha : 0 ≤ α) (hs : 1 ≤ S) (hc : 0 ≤ C) (hβ : β ≤ 1)
    (hmin : α ≤ 1/36) (hsize : ((a:ℝ)+b)+r ≤ α*(r*g))
    (u c : Fin n → ℝ) (hu : ∀ x, 0 ≤ u x) (hdev : ∀ x, u x ≤ |c x|)
    (hcoef : ∀ x, |c x| ≤ C) (hzero : ∑ x, c x = 0) (hss : ∑ x, c x^2 ≤ r*S^2) :
    let B := 128*C
    let w (x : Fin n) := 1+1/S^2*(g:ℝ)*u x
    DesignationData univ a b w c β C 12 r S α ∧
      ∃ X, 0 ≤ X ∧ X ≤ 64*12*(1+Real.exp B+B)*16^2*(1/S)^2 ∧
        NodeCyclicTilt r g M a w X := by
  intro B w
  have hn' : 0 < n := by nlinarith
  have hn₀ : (r:ℝ)*g ≤ 2*n := by exact_mod_cast (show r*g ≤ 2*n by omega)
  have hsum : (a:ℝ)+b ≤ 2*α*n := by nlinarith [mul_le_mul_of_nonneg_left hn₀ ha]
  have hsize' : 2*(a+b) ≤ n := by
    exact_mod_cast (show 2*((a:ℝ)+b) ≤ n by nlinarith)
  have hp : ((a:ℝ)+b)/n ≤ 12*α := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hη : (a:ℝ)/n ≤ 2/g := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show a*g ≤ 2*n by nlinarith)
  have hs' : 0 < S := by linarith
  have hsq : ∑ x, u x^2 ≤ r*S^2 := by
    refine le_trans (sum_le_sum fun x _ => ?_) hss
    simpa only [sq_abs] using pow_le_pow_left₀ (hu x) (hdev x) 2
  have ht : (2/(g:ℝ))^2*(∑ x,(w x-1)^2) ≤ r*(12*(α*S+1/S))^2 := by
    simp only [w,add_sub_cancel_left,mul_pow,← mul_sum]
    calc
      _ ≤ (2/(g:ℝ))^2*((1/S^2)^2*(g:ℝ)^2*(r*S^2)) := by gcongr
      _ = r*(2*(1/S))^2 := by field_simp
      _ ≤ _ := by
        have hq : 2*(1/S) ≤ 12*(α*S+1/S) := by
          exact mul_le_mul (by norm_num) (le_add_of_nonneg_left (mul_nonneg ha hs'.le)) (by positivity) (by norm_num)
        rw [← mul_pow (12:ℝ)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
  have hw (x) : β ≤ w x := by
    exact hβ.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hu x)))
  refine ⟨node_designation_data w c β C 12 S α _ hn' hsize' hw hcoef hzero hss
    (by norm_num) hs' ha hp hη ht,?_⟩
  have hosc (x y) : 128*(1/S^2)*|u x-u y| ≤ B := by
    have h : |u x-u y| ≤ C := by
      rw [abs_le]
      constructor <;> linarith [hu x,hu y,hdev x,hdev y,hcoef x,hcoef y]
    unfold B
    exact mul_le_mul (by nlinarith [show 1/S^2 ≤ 1 by rw [div_le_one (by positivity)];nlinarith])
      h (abs_nonneg _) (by norm_num)
  have hcy := node_cyclic_marked hr hg hm hM hn u hu (1/S^2) B (by positivity)
    (by unfold B; positivity) hosc
  refine ⟨_,by unfold B; positivity,?_,hcy⟩
  apply mul_le_mul_of_nonneg_left _ (by unfold B; positivity)
  calc
    _ ≤ (1/S^2)^2*((r:ℝ)*S^2)/r := by gcongr
    _ = (1/S)^2 := by field_simp

end Window.Pairs
