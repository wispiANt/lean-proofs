module

public import Joined.PartitionProductRemoval

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

/-- Removing one label from the sampling space multiplies the mean of a
nonnegative test by at most the reciprocal probability of avoiding the label. -/
theorem partition_avoid_mean {V : Finset ℕ} {k x : ℕ} (hx : x ∈ V)
    (hk : k ≤ (V.erase x).card) (F : Finset ℕ → ℝ) (hF : ∀ A, 0 ≤ F A) :
    (1 - (k : ℝ) / V.card) * avg (V.erase x) k F ≤ avg V k F := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp [avg]
  have hV : k ≤ V.card := hk.trans (card_le_card (erase_subset _ _))
  have he := avg_split (a := k-1) hx
    (show k-1+1 ≤ V.card by rwa [Nat.sub_add_cancel hk₀]) F
  rw [Nat.sub_add_cancel hk₀, Nat.cast_sub hk₀, Nat.cast_one, sub_add_cancel] at he
  have hn := avg_nonneg (V := V.erase x) (a := k-1) (fun A _ _ => hF (insert x A))
  calc
    _ ≤ (k : ℝ) / V.card * avg (V.erase x) (k-1) (fun A => F (insert x A)) +
        (1 - (k : ℝ) / V.card) * avg (V.erase x) k F :=
       le_add_of_nonneg_left (mul_nonneg (by positivity) hn)
    _ = _ := by
      rw [he]

/-- The same estimate for a test on two independent slices, with an excluded
label in the first part. -/
theorem partition_product_avoid_mean {V W : Finset ℕ} {k l x : ℕ} (hx : x ∈ V)
    (hk : k ≤ (V.erase x).card) (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, 0 ≤ F A B) :
    (1 - (k : ℝ) / V.card) * avg (V.erase x) k (fun A => avg W l (F A)) ≤
      avg V k (fun A => avg W l (F A)) :=
  partition_avoid_mean hx hk _ (fun A => avg_nonneg (fun B _ _ => hF A B))

/-- The product deletion mean on the two remaining slices. The rank of the
test may differ from the rank of the deleted row in either part. -/
theorem partition_product_deletion_mean {V W : Finset ℕ} {k l a b : ℕ}
    (hV : k+a ≤ V.card) (hW : l+b ≤ W.card) (F : Finset ℕ → Finset ℕ → ℝ) :
    avg V a (fun A => avg W b (fun B =>
      avg (sdiff V A) k (fun C => avg (sdiff W B) l (F C)))) =
      avg V k (fun C => avg W l (F C)) := by
  have h₀ (A : Finset ℕ) :
      avg W b (fun B => avg (sdiff V A) k (fun C => avg (sdiff W B) l (F C))) =
        avg (sdiff V A) k (fun C => avg W l (F C)) := by
    rw [partition_average_commute]
    exact avg_congr fun C _ _ => avg_disj hW (F C)
  simp only [h₀]
  exact avg_disj hV _

/-- When a label survives deletion in the other part from the pinned label,
the surviving link is sampled on two slices with one prescribed label
removed from each. Its mean is at most the original link divided by the
probability of avoiding the pinned label. -/
theorem partition_other_link_survival_mean {V W : Finset ℕ} {h k l x y : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 2 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (hx : x ∈ V) (hy : y ∈ W) (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, 0 ≤ F A B) :
    let b := avg V k (fun A => avg (W.erase y) (l-1) (fun B => F A (insert y B)))
    let T := avg (V.erase x) (k-1) (fun A => avg (W.erase y) l (fun B =>
      avg (sdiff (V.erase x) A) k (fun C =>
        avg (sdiff (W.erase y) B) (l-1) (fun D => F C (insert y D)))))
    ((h : ℝ)-1) * T ≤ h*b := by
  have hv : k+(k-1) ≤ (V.erase x).card := by
    have hh' := Nat.mul_le_mul_right k hh
    rw [card_erase_of_mem hx, hV]
    omega
  have hw : (l-1)+l ≤ (W.erase y).card := by
    have hh' := Nat.mul_le_mul_right l hh
    rw [card_erase_of_mem hy, hW]
    omega
  dsimp only
  rw [partition_product_deletion_mean hv hw (fun C D => F C (insert y D))]
  have ha := partition_product_avoid_mean (W := W.erase y) (l := l-1) hx (show k ≤ (V.erase x).card by omega)
    (fun C D => F C (insert y D)) (fun A B => hF A _)
  have hV' : (V.card : ℝ) = h*k := by exact_mod_cast hV
  rw [hV', show (k : ℝ) / (h*k) = 1/h by field_simp] at ha
  have hh' : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hm := mul_le_mul_of_nonneg_left ha hh'.le
  rw [← mul_assoc, show (h : ℝ) * (1-1/h) = h-1 by field_simp] at hm
  exact hm

end WindowCompare
