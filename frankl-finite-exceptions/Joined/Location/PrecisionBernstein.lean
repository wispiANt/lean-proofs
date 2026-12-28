module

public import Joined.Location.SplitScoreTail

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A conservative positive scale in the Bernstein bound also covers
constant scores and empty part rows. -/
theorem score_bernstein_upper_scales {α : Type*} [DecidableEq α] (M : Finset α)
    (k : ℕ) (hk : k ≤ M.card) (v : α → ℝ) (hv : ∑ x ∈ M, v x = 0)
    (B V t : ℝ) (_hB : 0 < B) (_hV : 0 < V) (ht : 0 < t)
    (hMax : ∀ x ∈ M, |v x| ≤ B)
    (hVar : (k:ℝ)/M.card*(∑ x ∈ M, (v x)^2) ≤ V) :
    smean M k (fun X => if t ≤ |∑ x ∈ X, v x| then (1:ℝ) else 0) ≤
      2*Real.exp (-(1/4:ℝ)*min (t^2/V) (t/B)) := by
  let W := (k:ℝ)/M.card*(∑ x ∈ M, (v x)^2)
  have hW : 0 ≤ W := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hW₀ : W = 0
  · have hScore : ∀ X ⊆ M, X.card = k → ∑ x ∈ X, v x = 0 := by
      intro X hX hXk
      by_cases hk₀ : k = 0
      · simp [card_eq_zero.mp (hXk.trans hk₀)]
      · have hK : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk₀
        have hMc : (0:ℝ) < M.card := by exact_mod_cast (Nat.pos_of_ne_zero hk₀).trans_le hk
        have hV₀ : ∑ x ∈ M, (v x)^2 = 0 :=
          (mul_eq_zero.mp hW₀).resolve_left (div_pos hK hMc).ne'
        apply sum_eq_zero
        intro x hx
        have he : v x^2 ≤ ∑ y ∈ M, (v y)^2 :=
          single_le_sum (fun y _ => sq_nonneg (v y)) (hX hx)
        rw [hV₀] at he
        nlinarith only [he]
    have he : smean M k (fun X => if t ≤ |∑ x ∈ X, v x| then (1:ℝ) else 0) = 0 := by
      rw [smean_congr (fun X hX hXk => by rw [hScore X hX hXk,abs_zero,ite_eq_right ht.not_ge]),
        smean_const hk]
    rw [he]
    positivity
  · have hW' : 0 < W := lt_of_le_of_ne hW (Ne.symm hW₀)
    have h := WindowSlices.score_bernstein_tail hk hv hMax ht.le
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    exact mul_le_mul_of_nonpos_left (min_le_min
      (div_le_div_of_nonneg_left (sq_nonneg t) hW' hVar) le_rfl) (by norm_num)

end Window.Location
