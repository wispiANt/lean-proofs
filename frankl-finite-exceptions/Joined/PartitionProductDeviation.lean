module

public import Joined.LastStretch.State

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_average_commute (V W : Finset ℕ) (a b : ℕ) (f : Finset ℕ → Finset ℕ → ℝ) :
    avg V a (fun A => avg W b (f A)) =
      avg W b (fun B => avg V a (fun A => f A B)) := by
  unfold avg
  simp only [← sum_div]
  rw [sum_comm, div_div, div_div, mul_comm]

/-- Mean-square concentration under independent random deletions from two
parts, using the disjoint-slice bounds on each part. The ranks of the two
deletions may differ from the two test ranks. -/
theorem partition_product_deviation {V W : Finset ℕ} {a b c d : ℕ} {r : ℝ}
    (hab : a + b ≤ V.card) (ha : a < V.card) (hcd : c + d ≤ W.card) (hc : c < W.card)
    (hVr : r^2 * (a*b) ≤ (V.card-a)*(V.card-b))
    (hWr : r^2 * (c*d) ≤ (W.card-c)*(W.card-d))
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A C, 0 ≤ F A C) (hF₁ : ∀ A C, F A C ≤ 1) :
    let μ := avg V a (fun A => avg W c (F A))
    r^2 * avg V b (fun B => avg W d (fun D =>
      (avg (V \ B) a (fun A => avg (W \ D) c (F A)) - μ)^2)) ≤ 4 * μ := by
  let μ := avg V a (fun A => avg W c (F A))
  let m (D : Finset ℕ) := avg V a (fun A => avg (W \ D) c (F A))
  let f (B D : Finset ℕ) := avg (V \ B) a (fun A => avg (W \ D) c (F A))
  have hm : avg W d m = μ := by
    unfold m μ
    rw [partition_average_commute]
    exact avg_congr fun A _ _ => avg_disj hcd (F A)
  have hfirst (D : Finset ℕ) (hD : D ⊆ W) (hDc : D.card = d) :
      r^2 * avg V b (fun B => (f B D-m D)^2) ≤ m D := by
    apply LastStretch.dev hab ha hVr
    · exact fun A => avg_nonneg fun C _ _ => hF₀ A C
    · apply fun A => avg_le _ (fun C _ _ => hF₁ A C)
      rw [card_sdiff_of_subset hD, hDc]
      omega
  have havg₁ : r^2 * avg W d (fun D => avg V b (fun B => (f B D-m D)^2)) ≤ μ := by
    rw [← avg_mul_left, ← hm]
    exact avg_mono hfirst
  have havg₂ : r^2 * avg W d (fun D => (m D-μ)^2) ≤ μ := by
    have h₁ (D : Finset ℕ) : m D = avg (W \ D) c (fun C => avg V a (fun A => F A C)) :=
      partition_average_commute _ _ _ _ _
    have h₂ : μ = avg W c (fun C => avg V a (fun A => F A C)) :=
      partition_average_commute _ _ _ _ _
    simp only [h₁, h₂]
    exact LastStretch.dev hcd hc hWr
      (fun C => avg_nonneg fun A _ _ => hF₀ A C)
      (fun C => avg_le ha.le (fun A _ _ => hF₁ A C))
  have hpoint (B D : Finset ℕ) :
      (f B D - μ)^2 ≤ 2 * ((f B D-m D)^2 + (m D-μ)^2) := by
    nlinarith only [sq_nonneg ((f B D-m D)-(m D-μ))]
  change r^2 * avg V b (fun B => avg W d (fun D => (f B D-μ)^2)) ≤ 4*μ
  rw [partition_average_commute V W b d]
  calc
    _ ≤ r^2 * avg W d (fun D => avg V b (fun B =>
      2 * ((f B D-m D)^2 + (m D-μ)^2))) :=
      mul_le_mul_of_nonneg_left (avg_mono fun D _ _ => avg_mono fun B _ _ => hpoint B D)
        (sq_nonneg r)
    _ ≤ _ := by
      simp only [avg_mul_left, avg_add, avg_const (show b ≤ V.card by omega)]
      nlinarith only [havg₁, havg₂]

end WindowCompare
