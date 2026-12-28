module

public import Joined.Tree.Cells
public import Joined.Tree.SliceLikelihood

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- For fixed marked-slot counts, the exponential of the log cell weight
is the total weight of the compatible marked subsets. -/
theorem exp_logCellLikelihood_eq (A T : Finset α) (w : α → ℝ) (j i : ℕ)
    (hT : T ⊆ A) (hj : j ≤ (A \ T).card) (hi : i ≤ T.card)
    (hw : ∀ x ∈ A, 0 < w x) :
    Real.exp (logCellLikelihood A w j i T) =
      ∑ S ∈ (A.powersetCard (j + i)).filter (fun S => (S ∩ T).card = i), ∏ x ∈ S, w x := by
  have h := cellWeight (A \ T) T w j i
    (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
  rw [sdiff_union_of_subset hT] at h
  rw [logCellLikelihood, Real.exp_add,
    Real.exp_log (es_pos (fun x hx => hw x (mem_sdiff.mp hx).1) hj),
    Real.exp_log (es_pos (fun x hx => hw x (hT hx)) hi)]
  exact h.symm

/-- Chi-square control for the actual finite two-cell likelihood at a
nonroot pool. The variance term uses the pool's size in this part,
and a lower bound for the size of its unexposed complement. -/
theorem pool_likelihood_second_moment (A : Finset α) (w : α → ℝ)
    (k j i : ℕ) (ε η osc B : ℝ) (hε : 0 < ε) (hη : 0 ≤ η) (hosc : 0 ≤ osc)
    (hw : ∀ x ∈ A, ε ≤ w x) (hwidth : ∀ x ∈ A, ∀ y ∈ A, |w x - w y| ≤ osc)
    (hi : i + 1 ≤ k) (hj : j + 1 ≤ A.card - k)
    (hsize : A.card ≤ 3 * (A.card - k)) (hi' : 2 * i ≤ k) (hj' : 2 * j ≤ A.card - k)
    (hηi : (i : ℝ) ≤ η * k) (hηj : (j : ℝ) ≤ η * A.card)
    (hB : 2 * (8 * η / ε) * osc ≤ B) :
    smean A k (fun T =>
      (Real.exp (logCellLikelihood A w j i T) /
        smean A k (fun S => Real.exp (logCellLikelihood A w j i S)) - 1)^2) ≤
      Real.exp ((1 + Real.exp B + B) * (2 * (8 * η / ε))^2 *
        (k / (A.card + 1 - k : ℕ)) * (∑ x ∈ A, (w x - 1)^2)) - 1 := by
  let L := 8 * η / ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hden₁ : (0 : ℝ) < (A.card - k : ℕ) - j := by
    have hj'' : (j : ℝ) + 1 ≤ (A.card - k : ℕ) := by exact_mod_cast hj
    linarith
  have hden₂ : (0 : ℝ) < (k : ℝ) - i := by
    have h' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    linarith
  have hcoef₁ : j / (ε * (((A.card - k : ℕ) : ℝ) - j)) ≤ 6 * η / ε := by
    have hs : (A.card : ℝ) ≤ 3 * (A.card - k : ℕ) := by exact_mod_cast hsize
    have hj'' : 2 * (j : ℝ) ≤ (A.card - k : ℕ) := by exact_mod_cast hj'
    rw [div_le_div_iff₀ (mul_pos hε hden₁) hε]
    have hh : (j : ℝ) ≤ 6 * η * (((A.card - k : ℕ) : ℝ) - j) :=
      hηj.trans ((mul_le_mul_of_nonneg_left
        (show (A.card : ℝ) ≤ 6 * (((A.card - k : ℕ) : ℝ) - j) by linarith) hη).trans_eq (by ring))
    nlinarith only [mul_le_mul_of_nonneg_right hh hε.le]
  have hcoef₂ : i / (ε * ((k : ℝ) - i)) ≤ 2 * η / ε := by
    have hi'' : 2 * (i : ℝ) ≤ k := by exact_mod_cast hi'
    rw [div_le_div_iff₀ (mul_pos hε hden₂) hε]
    have hh : (i : ℝ) ≤ 2 * η * ((k : ℝ) - i) :=
      hηi.trans ((mul_le_mul_of_nonneg_left
        (show (k : ℝ) ≤ 2 * ((k : ℝ) - i) by linarith) hη).trans_eq (by ring))
    nlinarith only [mul_le_mul_of_nonneg_right hh hε.le]
  have hcoef : j / (ε * (((A.card - k : ℕ) : ℝ) - j)) + i / (ε * ((k : ℝ) - i)) ≤ L :=
    (add_le_add hcoef₁ hcoef₂).trans_eq (by dsimp [L]; ring)
  have h := subset_likelihood_second_moment A k (by omega) (logCellLikelihood A w j i)
    w L osc hL hosc hwidth (fun x hx y hy T hT =>
      (logCellLikelihood_exchange A w ε k j i hε hw hj hi T hT hx hy).trans
        (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)))
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  have hE : 1 + Real.exp (2 * L * osc) + 2 * L * osc ≤ 1 + Real.exp B + B :=
    add_le_add (add_le_add_right (Real.exp_le_exp.mpr hB) 1) hB
  calc
    _ ≤ k * ((1 + Real.exp B + B) *
        ((2 * L)^2 * (∑ x ∈ A, (w x - 1)^2) / (A.card + 1 - k : ℕ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (by positivity)) (by positivity)
    _ = _ := by dsimp [L]; ring

end WindowTree
