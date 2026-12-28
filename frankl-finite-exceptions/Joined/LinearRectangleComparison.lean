module

public import Joined.FiniteHistoryLinearity
public import Joined.LinearTerminalGrowth
public import Joined.SignedHistoryRectangle

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The normalized terminal score conditions to the corresponding
linear score at every observed prefix. In particular the scale
gives the original score at the central prefix. -/
theorem centered_terminal_linear_prefix {n k t l : ℕ} (ht : t ≤ l) (hl : l < n)
    (c : Fin n → ℝ) (hc : ∑ x, c x = 0) (o : Equiv.Perm (Fin n)) :
    let scale : ℝ := ((n-k : ℕ) : ℝ)/((n-l : ℕ) : ℝ)
    finiteHistoryAverage (fun _ => 1) (fun p => scale*score c (orderedPrefix p l))
      (finiteOrderHistory t) o =
      (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ))*score c (orderedPrefix o t) := by
  classical
  intro scale
  have hW : finiteHistoryAverage (fun _ => 1) (fun p => scale*score c (orderedPrefix p l))
      (finiteOrderHistory t) o =
      scale*finiteHistoryAverage (fun _ => 1) (fun p => score c (orderedPrefix p l))
        (finiteOrderHistory t) o := by
    simp only [finiteHistoryAverage,one_mul,← mul_sum,mul_div_assoc]
  rw [hW,centered_score_prefix_tower ht hl.le o c hc (by omega)]
  have hL : ((n-l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-l ≠ 0 by omega)
  unfold scale
  field_simp

/-- A fixed relabelling changes a linear score by the centered
coefficient difference, with the same prefix normalization. -/
theorem centered_relabel_terminal_linear_prefix {n k t l : ℕ} (ht : t ≤ l) (hl : l < n)
    (c : Fin n → ℝ) (o σ : Equiv.Perm (Fin n)) :
    let d (x : Fin n) := c (σ x)-c x
    let scale : ℝ := ((n-k : ℕ) : ℝ)/((n-l : ℕ) : ℝ)
    finiteHistoryAverage (fun _ => 1) (fun p => scale*
      (score c ((orderedPrefix p l).map σ.toEmbedding)-score c (orderedPrefix p l)))
      (finiteOrderHistory t) o =
      (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ))*score d (orderedPrefix o t) := by
  intro d scale
  have hSum : ∑ x, d x = 0 := by simp only [d,sum_sub_distrib,Equiv.sum_comp,sub_self]
  have hScore (X : Row n) : score c (X.map σ.toEmbedding)-score c X = score d X := by
    simp only [score,sum_map,Equiv.toEmbedding_apply,d,sum_sub_distrib]
  simp only [hScore]
  exact centered_terminal_linear_prefix (k := k) ht hl d hSum o

end WindowRanks
