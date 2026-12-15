module

public import Brualdi.Counting

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ}

/-- Number of agreements in one column. -/
def colAgree (A B : Board r c) (x : Fin c) :=
  (univ.filter fun i => A i x = B i x).card

/-- Number of agreements in one row. -/
def rowAgree (A B : Board r c) (i : Fin r) :=
  (univ.filter fun x => A i x = B i x).card

private lemma line_count {n : ℕ} (u v : Fin n → Bool) :
    ((univ.filter fun i => u i = v i).card : ℝ) +
    ((univ.filter fun i => u i = true ∧ v i = false).card : ℝ) +
    ((univ.filter fun i => v i = true ∧ u i = false).card : ℝ) = n := by
  simp only [← sum_boole, ← sum_add_distrib]
  refine Eq.trans ?_ (show (∑ _ : Fin n, (1 : ℝ)) = n by simp)
  apply sum_congr rfl
  intro i _
  cases u i <;> cases v i <;> norm_num

private lemma row_total (P : Fin c → Finset (Fin r)) :
    (∑ i, rowCount P i) = ∑ x, ((P x).card : ℝ) := by
  simp only [rowCount, ← sum_boole]
  rw [sum_comm]
  simp

private lemma side_identity {n b : ℕ} (hn : 0 < n)
    (p q a : Fin b → ℝ) (d : ℝ)
    (he : ∀ i, p i = q i) (ha : ∀ i, a i + p i + q i = n)
    (hd : (∑ i, (p i + q i)) = d) :
    d/2 - (∑ i, (p i ^ 2 + q i ^ 2)) / (2 * (n : ℝ)) =
      (n : ℝ)*b/4 - (∑ i, a i ^ 2) / (4 * (n : ℝ)) := by
  have h (i : Fin b) : a i ^ 2 =
      (n : ℝ)^2 - 2*n*(p i + q i) + 2*(p i ^ 2 + q i ^ 2) := by
    have hi : a i = (n : ℝ) - p i - q i := by linarith [ha i]
    rw [hi, he i]
    ring
  have hs := sum_congr (rfl : (univ : Finset (Fin b)) = univ) (fun i _ => h i)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hs
  rw [sum_add_distrib] at hd
  rw [hd] at hs
  rw [hs, sum_add_distrib]
  field_simp
  ring

private lemma sub_maximum (a b d : ℝ) :
    d - max a b = min (d-a) (d-b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- Convert the two degree-square bounds into agreement penalties. -/
theorem agreement_identity (hr : 0 < r) (hc : 0 < c) (A B : Board r c) (h : SameMargins A B) :
    ((differences A B).card : ℝ)/2 -
      max ((∑ x, (((plus A B x).card : ℝ)^2 + ((plus B A x).card : ℝ)^2)) / (2 * (r : ℝ)))
        ((∑ i, ((rowCount (plus A B) i)^2 + (rowCount (plus B A) i)^2)) / (2 * (c : ℝ))) =
    (r : ℝ)*c/4 - max ((∑ x, (colAgree A B x : ℝ)^2)/(4*(r : ℝ)))
      ((∑ i, (rowAgree A B i : ℝ)^2)/(4*(c : ℝ))) := by
  have hd : (∑ x, (((plus A B x).card : ℝ) + (plus B A x).card)) =
      (differences A B).card := by exact_mod_cast (differences_card A B).symm
  rw [sub_maximum, sub_maximum]
  congr 1
  · apply side_identity hr _ _ _ _ _ _ hd
    · intro x
      exact_mod_cast h.balance.2 x
    · intro x
      exact line_count (fun i => A i x) (fun i => B i x)
  · rw [mul_comm (r : ℝ) (c : ℝ)]
    apply side_identity hc _ _ _ _ h.balance.1
    · intro i
      simp only [rowAgree, rowCount, plus, mem_filter, mem_univ, true_and]
      exact line_count (A i) (B i)
    · rw [sum_add_distrib, row_total, row_total, ← sum_add_distrib]
      exact hd

end BipartiteFeedback
