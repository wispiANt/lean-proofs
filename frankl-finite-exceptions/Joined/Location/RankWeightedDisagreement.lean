module

public import Joined.Location.RankTestMean
public import Joined.Location.RegressionStability

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Taking conditional means can only reduce absolute rank discrepancy. -/
theorem rank_weighted_disagreement {a : Parameters} (b : Split a) (g : Test a.n)
    (S : Finset ℤ) (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S)
    (I w : ℤ → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) :
    ∑ j ∈ S,b.W j*w j*|rankTestMean b g j-I j| ≤
      expectation (slice a.n a.d) (fun X => w (b.offset X)*|g X-I (b.offset X)|) := by
  have h (j : ℤ) : b.W j*|rankTestMean b g j-I j| ≤
      (∑ X ∈ b.rank j, |g X-I j|)/((slice a.n a.d).card:ℝ) := by
    by_cases hRank : (b.rank j).Nonempty
    · have hC : (0:ℝ) < (b.rank j).card := by exact_mod_cast hRank.card_pos
      have h := abs_sum_le_sum_abs (s := b.rank j) (f := fun X => g X-I j)
      have he : b.W j*|rankTestMean b g j-I j| =
          |∑ X ∈ b.rank j, (g X-I j)|/((slice a.n a.d).card:ℝ) := by
        unfold Split.W rankTestMean expectation
        rw [show (∑ X ∈ b.rank j, g X)/(↑(#(b.rank j)):ℝ)-I j =
          (∑ X ∈ b.rank j, (g X-I j))/(↑(#(b.rank j)):ℝ) by
          rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm ((b.rank j).card:ℝ),sub_div,
            mul_div_cancel_right₀ _ hC.ne']]
        rw [abs_div,abs_of_pos hC,div_mul_div_comm,
          mul_comm ((b.rank j).card:ℝ) |∑ X ∈ b.rank j, (g X-I j)|,
          mul_div_mul_right _ _ hC.ne']
      rw [he]
      exact div_le_div_of_nonneg_right h (by positivity)
    · simp [Split.W,not_nonempty_iff_eq_empty.mp hRank]
  have hSum := rank_test_mean_total b (fun X => w (b.offset X)*|g X-I (b.offset X)|) S hS
  rw [← hSum]
  apply sum_le_sum
  intro j hj
  have hEq : b.W j*rankTestMean b (fun X => w (b.offset X)*|g X-I (b.offset X)|) j =
      w j*((∑ X ∈ b.rank j, |g X-I j|)/((slice a.n a.d).card:ℝ)) := by
    by_cases hRank : (b.rank j).Nonempty
    · have hC : ((b.rank j).card:ℝ) ≠ 0 := by exact_mod_cast hRank.card_ne_zero
      unfold rankTestMean expectation Split.W
      have hE : ∑ X ∈ b.rank j,w (b.offset X)*|g X-I (b.offset X)| =
          w j*(∑ X ∈ b.rank j,|g X-I j|) := by
        rw [mul_sum]
        exact sum_congr rfl fun X hX => by rw [(mem_filter.mp hX).2]
      rw [hE]
      field_simp
      <;> ring
    · simp [Split.W,not_nonempty_iff_eq_empty.mp hRank]
  rw [hEq,show b.W j*w j*|rankTestMean b g j-I j| =
    w j*(b.W j*|rankTestMean b g j-I j|) by ring]
  exact mul_le_mul_of_nonneg_left (h j) (hw j hj)

set_option maxHeartbeats 650000 in
/-- The weighted discrepancy divides into the conditional sign errors
and the Cauchy–Schwarz cost of replacing the test by its threshold. -/
theorem weighted_disagreement_of_threshold {α : Type*} [DecidableEq α] (M : Finset α)
    (d : ℕ) (hd : d ≤ M.card) (g H I W : Finset α → ℝ)
    (hRange : ∀ X ⊆ M, X.card = d → |g X-H X| ≤ 1)
    (hw : ∀ X ⊆ M, X.card = d → 0 ≤ W X) :
    smean M d (fun X => W X*|g X-I X|) ≤
      smean M d (fun X => W X*|H X-I X|)+
      √(smean M d (fun X => (W X)^2)*smean M d (fun X => |g X-H X|)) := by
  have h : smean M d (fun X => W X*|g X-I X|) ≤
      smean M d (fun X => W X*|H X-I X|)+smean M d (fun X => W X*|g X-H X|) := by
    rw [← smean_add]
    apply smean_mono
    intro X hX hXd
    rw [← mul_add,add_comm |H X-I X|]
    exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (hw X hX hXd)
  have hSq : smean M d (fun X => |g X-H X|^2) ≤ smean M d (fun X => |g X-H X|) := by
    apply smean_mono
    intro X hX hXd
    rw [pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (hRange X hX hXd)
  have hCS := _root_.Location.smean_cauchy_schwarz M d hd W (fun X => |g X-H X|)
  have hV : 0 ≤ smean M d (fun X => (W X)^2) := smean_nonneg fun _ _ _ => sq_nonneg _
  have hW : 0 ≤ smean M d (fun X => W X*|g X-H X|) :=
    smean_nonneg fun X hX hXd => mul_nonneg (hw X hX hXd) (abs_nonneg _)
  have hP := hCS.trans (mul_le_mul_of_nonneg_left hSq hV)
  exact h.trans (add_le_add_right ((Real.le_sqrt hW (by
    exact mul_nonneg hV (smean_nonneg fun _ _ _ => abs_nonneg _))).2 hP) _)

end Window.Location
