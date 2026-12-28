module

public import Joined.NodeCyclicDensity
public import Joined.NodeDesignationData

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_full_design {n r g M a b : ℕ}
    (hr : 0 < r) (hg : 0 < g) (hM : 20*M ≤ g) (hn : 19*(r*g) ≤ 20*n)
    (α S C β : ℝ) (ha : 0 ≤ α) (hs : 0 < S) (hc : 0 ≤ C) (hβ : 0 < β)
    (hmin : α ≤ 1/36) (hsize : ((a:ℝ)+b)+r ≤ α*(r*g))
    (w c : Fin n → ℝ) (hw : ∀ x, β ≤ w x) (hdev : ∀ x, |w x-1| ≤ 2*|c x|)
    (hcoef : ∀ x, |c x| ≤ C) (hzero : ∑ x, c x = 0) (hss : ∑ x, c x^2 ≤ r*S^2) :
    let B := 2*(8*(6/36)/β)*(4*C)
    DesignationData univ a b w c β C 12 r S α ∧
      ∃ X, 0 ≤ X ∧ X ≤ 12*(1+Real.exp B+B)*(16/β)^2*(12*(α*S))^2 ∧
        NodeCyclicTilt r g M a w X := by
  intro B
  have hn' : 0 < n := by nlinarith
  have hn₀ : (r:ℝ)*g ≤ 2*n := by exact_mod_cast (show r*g ≤ 2*n by omega)
  have hsum : (a:ℝ)+b ≤ 2*α*n := by nlinarith [mul_le_mul_of_nonneg_left hn₀ ha]
  have hsize' : 2*(a+b) ≤ n := by
    exact_mod_cast (show 2*((a:ℝ)+b) ≤ n by nlinarith)
  have hp : ((a:ℝ)+b)/n ≤ 12*α := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨W,hW,hη⟩ := node_cyclic_density (marks:=a) hr hg hn α ha (by linarith)
  let η := max (2*(W:ℝ)/g) ((a:ℝ)/n)
  have hη₀ : 0 ≤ η := by unfold η; positivity
  have hη' : η ≤ 6/36 := hη.trans (by linarith)
  have hsq : ∑ x, (w x-1)^2 ≤ 4*(r*S^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hss (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hdev x) 2
    rw [sq_abs,mul_pow,sq_abs] at h
    norm_num at h; exact h
  have ht : η^2*(∑ x,(w x-1)^2) ≤ r*(12*(α*S))^2 := by
    refine (mul_le_mul (pow_le_pow_left₀ hη₀ hη 2) hsq (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have ho (x y) : |w x-w y| ≤ 4*C := by
    linarith [abs_sub_le (w x) 1 (w y), abs_sub_comm (w y) 1, hdev x,hdev y,hcoef x,hcoef y]
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨node_designation_data w c β C 12 S α η hn' hsize' hw hcoef hzero hss (by norm_num)
    hs ha hp (le_max_right _ _) (ht.trans ?_),?_⟩
  · gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hc' := node_cyclic_full hr hg hM hn hW w β (4*C) B hβ (by positivity) hB hw ho
      (hη'.trans (by norm_num)) (by unfold B; gcongr)
    refine ⟨_,?_,?_,hc'⟩
    · positivity
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by positivity),mul_comm _ (r:ℝ)]
      exact ht

end Window.Pairs
