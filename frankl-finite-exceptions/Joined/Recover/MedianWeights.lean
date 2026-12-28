module

public import Joined.Recover.PrefixMedian
public import Joined.Recover.PrefixPriceIdentity
public import Joined.Recover.RankSplit

@[expose] public section

open Finset

namespace Window.Recover

noncomputable def leftPrefixWeight (G : Finset ℕ) (p : G → ℝ) (x : ℕ) : ℝ :=
  ∑ j : G, if j.val ≤ x then p j else 0

noncomputable def rightPrefixWeight (G : Finset ℕ) (p : G → ℝ) (x : ℕ) : ℝ :=
  ∑ j : G, if x < j.val then p j else 0

theorem prefix_weight_unit (G : Finset ℕ) (p : G → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hP : ∑ j, p j=1) (x : ℕ) :
    (0 ≤ leftPrefixWeight G p x ∧ leftPrefixWeight G p x ≤ 1) ∧
    (0 ≤ rightPrefixWeight G p x ∧ rightPrefixWeight G p x ≤ 1) := by
  have hh (P : G → Prop) [DecidablePred P] :
      0 ≤ (∑ j : G, if P j then p j else 0) ∧ (∑ j : G, if P j then p j else 0) ≤ 1 := by
    constructor
    · exact sum_nonneg fun j _ => by split_ifs <;> simp [hp j]
    · rw [← hP]
      exact sum_le_sum fun j _ => by split_ifs <;> simp [hp j]
  exact ⟨hh _,hh _⟩

/-- The median forces the left weights and the right weights beyond it
to be at most one half. -/
theorem prefix_median_weights (G : Finset ℕ) (p : G → ℝ) (hp : ∀ j, 0 ≤ p j)
    {m : ℕ} (hL : (∑ j ∈ (univ : Finset G).filter (fun j : G => j.val < m), p j) ≤ 1/2)
    (hR : (∑ j ∈ (univ : Finset G).filter (fun j : G => m < j.val), p j) ≤ 1/2) :
    (∀ x < m, leftPrefixWeight G p x ≤ 1/2) ∧
      ∀ x ≥ m, rightPrefixWeight G p x ≤ 1/2 := by
  constructor
  · intro x hx
    unfold leftPrefixWeight
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (fun j hj =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_lt hx⟩) (fun j _ _ => hp j)).trans hL
  · intro x hx
    unfold rightPrefixWeight
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (fun j hj =>
      mem_filter.mpr ⟨mem_univ _,hx.trans_lt ((mem_filter.mp hj).2)⟩) (fun j _ _ => hp j)).trans hR

/-- Rounding the median down to a pure width leaves at most one cell of
right-hand weights outside the one-half bound. -/
theorem median_right_exception_count (a : Parameters) (G : Finset ℕ) (p : G → ℝ)
    (hp : ∀ j, 0 ≤ p j) {m J : ℕ} (hM : width a J ≤ a.n)
    (hm : m < width a J+a.r)
    (hR : (∑ j ∈ (univ : Finset G).filter (fun j : G => m < j.val), p j) ≤ 1/2) :
    ((univ : Finset (Fin (a.n-width a J))).filter
      (fun x => 1/2 < rightPrefixWeight G p (width a J+x.val))).card ≤ a.r := by
  have hh (x : ℕ) (hx : m ≤ x) : rightPrefixWeight G p x ≤ 1/2 := by
    unfold rightPrefixWeight
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (fun j hj =>
      mem_filter.mpr ⟨mem_univ _,hx.trans_lt ((mem_filter.mp hj).2)⟩) (fun j _ _ => hp j)).trans hR
  have hsub : ((univ : Finset (Fin (a.n-width a J))).filter
      (fun x => 1/2 < rightPrefixWeight G p (width a J+x.val))) ⊆
    univ.filter (fun x : Fin (a.n-width a J) => x.val<a.r) := by
    intro x hx
    have hbad := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! hn
    have hp' := hh (width a J+x.val) (by omega)
    exact hbad.not_ge hp'
  have h := card_le_card hsub
  change _ ≤ (initialSegment (a.n-width a J) a.r).card at h
  exact h.trans (by
    by_cases hr : a.r ≤ a.n-width a J
    · rw [card_initialSegment hr]
    · exact (card_le_univ _).trans (by simp; omega))

end Window.Recover
