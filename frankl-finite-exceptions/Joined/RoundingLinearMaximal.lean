module

public import Joined.LinearRectangleComparison
public import Joined.OrderHistoryTransport
public import Joined.RoundingLinearGrowthBound
public import Joined.UniformSignedRectangleConditional

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 550000 in
/-- For a centered coefficient vector, its normalized score over
the entire prefix interval differs from the central score by a
square-maximal bound at the width scale. -/
theorem rounding_linear_prefix_maximal {n k l W : ℕ}
    (hk : 2 ≤ k-W) (hl : k+W = l) (hL : l+l ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x, c x = 0) :
    let B (t : ℕ) (o : Equiv.Perm (Fin n)) :=
      (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ))*score c (orderedPrefix o t)
    (𝔼 o : Equiv.Perm (Fin n),
      ((range (2*W+1)).sup' nonempty_range_add_one fun j => |B (k-W+j) o-B k o|)^2)
      ≤ (512*(W : ℝ)/(n : ℝ))*(∑ x, (c x)^2) := by
  classical
  intro B
  let m := k-W
  let T := 2*W
  have hm : m+T = l := by dsimp [m,T]; omega
  have hm' : m ≤ k := Nat.sub_le _ _
  have hL' : l < n := by omega
  let F (o : Equiv.Perm (Fin n)) := B l o-B m o
  let A (i : ℕ) (o : Equiv.Perm (Fin n)) := B (m+i) o-B m o
  let h (i : ℕ) := finiteOrderHistory (n := n) (m+i)
  have hF (i : ℕ) (hi : i ≤ T) (o : Equiv.Perm (Fin n)) :
      finiteHistoryAverage (fun _ => 1) F (h i) o = A i o := by
    unfold F A
    have ht : m+i ≤ l := by omega
    rw [finite_history_average_sub _ _ _ _ _]
    rw [centered_terminal_linear_prefix (k := k) ht hL' c hc o]
    congr 1
    simp only [finite_history_unweighted_expect]
    apply (expect_congr rfl (fun p hp => ?_)).trans
    · rw [expect_const]
      exact ⟨o,by simp⟩
    · have H := finite_order_history_nested (show m ≤ m+i by omega) (by simpa [h] using hp)
      unfold B
      rw [prefix_eq_of_history_eq H]
  let S (o : Equiv.Perm (Fin n)) := (range (T+1)).sup' nonempty_range_add_one fun j => |A j o|
  have hS : (𝔼 o : Equiv.Perm (Fin n), (S o)^2) ≤
      16*(𝔼 o : Equiv.Perm (Fin n), (F o)^2) := by
    have H := uniform_signed_rectangle_conditional T 0 h (fun _ (_ : Unit) => ())
      (fun o _ => F o) (fun i _ o _ => A i o)
      (fun i hi j hj o x => by
        simp only [finiteHistoryAverage,univ_unique,filter_singleton,true_iff,if_true,
          sum_singleton,one_mul,div_one]
        simpa only [finiteHistoryAverage,one_mul] using (hF i hi o).symm)
      (fun i j hij p q hp => finite_order_history_nested (Nat.add_le_add_left hij _) hp)
      (fun _ _ _ _ _ _ => rfl)
    simpa only [S,univ_unique,expect_singleton,Nat.zero_add,range_one,sup'_singleton] using H
  have hForward (o : Equiv.Perm (Fin n)) (j : ℕ) (hj : j ∈ range (T+1)) :
      |B (m+j) o-B k o| ≤ 2*S o := by
    have hkT : k-m ∈ range (T+1) := by
      rw [mem_range]
      dsimp [m,T]
      omega
    have h₁ : |A j o| ≤ S o := le_sup' (fun j => |A j o|) hj
    have h₂ : |B k o-B m o| ≤ S o := by
      have H := le_sup' (fun j => |A j o|) hkT
      simpa only [A,Nat.add_sub_of_le hm'] using H
    have h₃ := abs_sub (B (m+j) o-B m o) (B k o-B m o)
    rw [sub_sub_sub_cancel_right] at h₃
    nlinarith only [h₁,h₂,h₃]
  have hMax : (𝔼 o : Equiv.Perm (Fin n),
      ((range (T+1)).sup' nonempty_range_add_one fun j => |B (m+j) o-B k o|)^2) ≤
      4*(𝔼 o : Equiv.Perm (Fin n), (S o)^2) := by
    rw [mul_expect]
    apply expect_le_expect
    intro o _
    have h₀ : 0 ≤ (range (T+1)).sup' nonempty_range_add_one fun j => |B (m+j) o-B k o| :=
      (abs_nonneg (B m o-B k o)).trans (by
        simpa only [Nat.add_zero] using le_sup' (fun j => |B (m+j) o-B k o|) (mem_range.mpr (Nat.zero_lt_succ T)))
    have H := pow_le_pow_left₀ h₀ (sup'_le _ _ (hForward o)) 2
    convert H using 1 <;> ring
  have hScale : (((n-k : ℕ) : ℝ)/((n-m : ℕ) : ℝ)) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (show 0 < n-m by omega))).mpr
    exact_mod_cast Nat.sub_le_sub_left hm' n
  have hScale₀ : 0 ≤ (((n-k : ℕ) : ℝ)/((n-m : ℕ) : ℝ)) := by positivity
  have hFactor (o : Equiv.Perm (Fin n)) : F o =
      (((n-k : ℕ) : ℝ)/((n-m : ℕ) : ℝ))*
        ((((n-m : ℕ) : ℝ)/((n-l : ℕ) : ℝ))*score c (orderedPrefix o l)-score c (orderedPrefix o m)) := by
    unfold F B
    have hnM : ((n-m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-m ≠ 0 by omega)
    field_simp
  have hGrowth := rounding_linear_growth_bound hk (show m ≤ l by omega) hL c hc
  dsimp only at hGrowth
  have hTerm : (𝔼 o : Equiv.Perm (Fin n), (F o)^2) ≤
      (4*(T : ℝ)/(n : ℝ))*(∑ x, (c x)^2) := by
    refine (expect_le_expect (g := fun o => ((((n-m : ℕ) : ℝ)/((n-l : ℕ) : ℝ))*score c (orderedPrefix o l)-score c (orderedPrefix o m))^2) (fun o _ => ?_)).trans ?_
    · rw [hFactor,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hScale₀ hScale)
    · rwa [show l-m = T by omega] at hGrowth
  have hResult := hMax.trans (mul_le_mul_of_nonneg_left
    (hS.trans (mul_le_mul_of_nonneg_left hTerm (by norm_num))) (by norm_num))
  refine hResult.trans_eq ?_
  simp only [T,Nat.cast_mul,Nat.cast_ofNat]
  ring

end WindowRanks
