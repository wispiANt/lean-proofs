module

public import Mathlib.Data.Fintype.Sum
public import Joined.WindowMerge.GridPathMaximal
public import Joined.WindowMerge.MarkGridLaw

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- On a fixed grid, a triple has either one AB mark, one BO mark,
or no visible mark. -/
abbrev TwoEdgeGridMark (n m : ℕ) := (Fin (n+1) ⊕ Fin (m+1)) ⊕ Unit

def twoEdgeGridMass {n m : ℕ} (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ)
    (κ rateRight : ℝ) : TwoEdgeGridMark n m → ℝ
  | .inl (.inl i) => gridMarkMass s κ i.castSucc
  | .inl (.inr j) => gridMarkMass t rateRight j.castSucc
  | .inr _ => 1 - κ*s (Fin.last n) - rateRight*t (Fin.last m)

def twoEdgeLeftBin {n m : ℕ} : TwoEdgeGridMark n m → Fin (n+2)
  | .inl (.inl i) => i.castSucc
  | _ => Fin.last (n+1)

def twoEdgeRightBin {n m : ℕ} : TwoEdgeGridMark n m → Fin (m+2)
  | .inl (.inr i) => i.castSucc
  | _ => Fin.last (m+1)

private theorem grid_visible_mass {n : ℕ} (s : Fin (n+1) → ℝ) (κ : ℝ) :
    (∑ i : Fin (n+1), gridMarkMass s κ i.castSucc) = κ*s (Fin.last n) := by
  have h := grid_mark_mass_cdf s κ (Fin.last n)
  rw [Fin.sum_univ_castSucc] at h
  have hi (i : Fin (n+1)) : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  simpa [Fin.val_last, hi] using h

private theorem grid_last_mass {n : ℕ} (s : Fin (n+1) → ℝ) (κ : ℝ) :
    gridMarkMass s κ (Fin.last (n+1)) = 1-κ*s (Fin.last n) := by
  have h := grid_mark_mass_total s κ
  rw [Fin.sum_univ_castSucc,grid_visible_mass] at h
  linarith

theorem two_edge_grid_mass_nonneg {n m : ℕ} (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ)
    (κ rateRight : ℝ) (hκ : 0 ≤ κ) (hrateRight : 0 ≤ rateRight)
    (hs : Monotone s) (ht : Monotone t)
    (hs₀ : ∀ i, 0 ≤ s i) (ht₀ : ∀ i, 0 ≤ t i)
    (hclip : κ*s (Fin.last n)+rateRight*t (Fin.last m) ≤ 1) (x : TwoEdgeGridMark n m) :
    0 ≤ twoEdgeGridMass s t κ rateRight x := by
  rcases x with (i | j) | x
  · refine grid_mark_mass_nonneg s κ hκ hs hs₀ (fun k => ?_) i.castSucc
    have h := mul_le_mul_of_nonneg_left (hs (Fin.le_last k)) hκ
    linarith only [h,hclip,mul_nonneg hrateRight (ht₀ (Fin.last m))]
  · refine grid_mark_mass_nonneg t rateRight hrateRight ht ht₀ (fun k => ?_) j.castSucc
    have h := mul_le_mul_of_nonneg_left (ht (Fin.le_last k)) hrateRight
    linarith only [h,hclip,mul_nonneg hκ (hs₀ (Fin.last n))]
  · change 0 ≤ 1-κ*s (Fin.last n)-rateRight*t (Fin.last m)
    linarith

theorem two_edge_grid_left_marginal {n m : ℕ} (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ)
    (κ rateRight : ℝ) (f : Fin (n+2) → ℝ) :
    (∑ x : TwoEdgeGridMark n m, twoEdgeGridMass s t κ rateRight x * f (twoEdgeLeftBin x)) =
      ∑ i, gridMarkMass s κ i * f i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [twoEdgeGridMass,twoEdgeLeftBin,Fintype.sum_unique]
  rw [← Finset.sum_mul,grid_visible_mass,grid_last_mass]
  ring

theorem two_edge_grid_right_marginal {n m : ℕ} (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ)
    (κ rateRight : ℝ) (f : Fin (m+2) → ℝ) :
    (∑ x : TwoEdgeGridMark n m, twoEdgeGridMass s t κ rateRight x * f (twoEdgeRightBin x)) =
      ∑ i, gridMarkMass t rateRight i * f i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [twoEdgeGridMass,twoEdgeRightBin,Fintype.sum_unique]
  rw [← Finset.sum_mul,grid_visible_mass,grid_last_mass]
  ring

/-- The two edge marginals are independent bin laws over triples.
The two edges within a single triple can be dependent. -/
theorem two_edge_grid_product_marginals {n m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ) (κ rateRight : S → ℝ)
    (f : (S → Fin (n+2)) → ℝ) (g : (S → Fin (m+2)) → ℝ) :
    ((∑ x : S → TwoEdgeGridMark n m, (∏ k, twoEdgeGridMass s t (κ k) (rateRight k) (x k)) *
        f (fun k => twoEdgeLeftBin (x k))) =
        ∑ y, (∏ k, gridMarkMass s (κ k) (y k))*f y) ∧
    ((∑ x : S → TwoEdgeGridMark n m, (∏ k, twoEdgeGridMass s t (κ k) (rateRight k) (x k)) *
        g (fun k => twoEdgeRightBin (x k))) =
        ∑ y, (∏ k, gridMarkMass t (rateRight k) (y k))*g y) := by
  constructor <;> rw [product_pushforward] <;>
    refine Finset.sum_congr rfl fun y _ => congrArg (fun r : ℝ => r * _) ?_ <;>
    refine Finset.prod_congr rfl fun k _ => ?_
  · have h := two_edge_grid_left_marginal s t (κ k) (rateRight k)
      (fun i => if i = y k then (1 : ℝ) else 0)
    simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  · have h := two_edge_grid_right_marginal s t (κ k) (rateRight k)
      (fun i => if i = y k then (1 : ℝ) else 0)
    simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

/-- Score in the middle position after the two edges have been read
at possibly different times. -/
def twoEdgeMiddleScore {n m : ℕ} (a b o : ℝ) (i : Fin (n+1)) (j : Fin (m+1)) :
    TwoEdgeGridMark n m → ℝ
  | .inl (.inl k) => if k ≤ i then a else b
  | .inl (.inr k) => if k ≤ j then o else b
  | .inr _ => b

theorem two_edge_middle_score_decomposition {n m : ℕ} {S : Type*} [Fintype S]
    (a b o : S → ℝ) (x : S → TwoEdgeGridMark n m)
    (i : Fin (n+1)) (j : Fin (m+1)) (s z : ℝ) :
    (∑ k, twoEdgeMiddleScore (a k) (b k) (o k) i j (x k)) - (∑ k, b k) - s + z =
      ((∑ k, if (twoEdgeLeftBin (x k)).val ≤ i.val then a k-b k else 0)-s) +
      ((∑ k, if (twoEdgeRightBin (x k)).val ≤ j.val then o k-b k else 0)+z) := by
  have h (k : S) : twoEdgeMiddleScore (a k) (b k) (o k) i j (x k) =
      b k + (if (twoEdgeLeftBin (x k)).val ≤ i.val then a k-b k else 0) +
        (if (twoEdgeRightBin (x k)).val ≤ j.val then o k-b k else 0) := by
    rcases x k with (l | r) | u
    · have hn : ¬ m+1 ≤ j.val := by omega
      change (if l ≤ i then a k else b k) = b k + (if l ≤ i then a k-b k else 0) +
        (if m+1 ≤ j.val then o k-b k else 0)
      simp only [hn,ite_false,add_zero]
      split <;> ring
    · have hn : ¬ n+1 ≤ i.val := by omega
      change (if r ≤ j then o k else b k) = b k + (if n+1 ≤ i.val then a k-b k else 0) +
        (if r ≤ j then o k-b k else 0)
      simp only [hn,ite_false,add_zero]
      split <;> ring
    · have hn : ¬ n+1 ≤ i.val := by omega
      have hm : ¬ m+1 ≤ j.val := by omega
      change b k = b k + (if n+1 ≤ i.val then a k-b k else 0) +
        (if m+1 ≤ j.val then o k-b k else 0)
      simp [hn,hm]
  simp only [h,Finset.sum_add_distrib]
  ring

end
end WindowMerge
