module

public import Joined.RemovalCoupling

@[expose] public section

open Finset

namespace WindowRanks

/-- A product-slice average can be taken in either order. -/
theorem sliceAvg_commute {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (W : Finset β) (k l : ℕ) (f : Finset α → Finset β → ℝ) :
    sliceAvg V k (fun X => sliceAvg W l (fun Y => f X Y)) =
      sliceAvg W l (fun Y => sliceAvg V k (fun X => f X Y)) := by
  unfold sliceAvg
  simp only [← sum_div, div_div]
  rw [sum_comm, mul_comm]

/-- Deleting initial segments in both independent parts improves the
passing density. The unconditioned average is one of the three comparisons
used in the complement repair. -/
theorem trim_product_density {α β : Type*} [DecidableEq α] [DecidableEq β]
    [LinearOrder α] [LinearOrder β]
    (V V' : Finset α) (W W' : Finset β) (hV : V' ⊆ V) (hW : W' ⊆ W)
    (hv : ∀ x ∈ V \ V', ∀ y ∈ V', x < y) (hw : ∀ x ∈ W \ W', ∀ y ∈ W', x < y)
    (k l : ℕ) (hk : k ≤ V'.card) (hl : l ≤ W'.card)
    (f : Finset α → Finset β → ℝ)
    (hLeft : ∀ Y, ∀ X ⊆ V, ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      f X Y ≤ f (insert y (X.erase x)) Y)
    (hRight : ∀ X, ∀ Y ⊆ W, ∀ x ∈ Y, ∀ y ∈ W, y ∉ Y → x < y →
      f X Y ≤ f X (insert y (Y.erase x))) :
    sliceAvg V k (fun X => sliceAvg W l (f X)) ≤
      sliceAvg V' k (fun X => sliceAvg W' l (f X)) := by
  calc
    _ ≤ sliceAvg V k (fun X => sliceAvg W' l (f X)) := by
      apply avg_mono
      intro X _ _
      exact remove_initial_segment_increases_average W W' hW hw l hl (f X) (hRight X)
    _ ≤ _ := by
      rw [sliceAvg_commute V W', sliceAvg_commute V' W']
      apply avg_mono
      intro Y _ _
      exact remove_initial_segment_increases_average V V' hV hv k hk (fun X => f X Y) (hLeft Y)

/-- The same operation preserves the lower bound for each link at a
retained left label. The tag is fixed during the uniform replacement. -/
theorem trim_product_left_link {α β : Type*} [DecidableEq α] [DecidableEq β]
    [LinearOrder α] [LinearOrder β]
    (V V' : Finset α) (W W' : Finset β) (hV : V' ⊆ V) (hW : W' ⊆ W)
    (hv : ∀ x ∈ V \ V', ∀ y ∈ V', x < y) (hw : ∀ x ∈ W \ W', ∀ y ∈ W', x < y)
    (k l : ℕ) (hk : k+1 ≤ V'.card) (hl : l ≤ W'.card)
    (f : Finset α → Finset β → ℝ)
    (hLeft : ∀ Y, ∀ X ⊆ V, ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      f X Y ≤ f (insert y (X.erase x)) Y)
    (hRight : ∀ X, ∀ Y ⊆ W, ∀ x ∈ Y, ∀ y ∈ W, y ∉ Y → x < y →
      f X Y ≤ f X (insert y (Y.erase x))) (z : α) (hz : z ∈ V') :
    sliceAvg (V.erase z) k (fun X => sliceAvg W l (f (insert z X))) ≤
      sliceAvg (V'.erase z) k (fun X => sliceAvg W' l (f (insert z X))) := by
  calc
    _ ≤ sliceAvg (V.erase z) k (fun X => sliceAvg W' l (f (insert z X))) := by
      apply avg_mono
      intro X _ _
      exact remove_initial_segment_increases_average W W' hW hw l hl (f (insert z X))
        (hRight (insert z X))
    _ ≤ _ := by
      rw [sliceAvg_commute (V.erase z) W', sliceAvg_commute (V'.erase z) W']
      apply avg_mono
      intro Y _ _
      exact remove_initial_segment_increases_link V V' hV hv k hk (fun X => f X Y) (hLeft Y) z hz

end WindowRanks
