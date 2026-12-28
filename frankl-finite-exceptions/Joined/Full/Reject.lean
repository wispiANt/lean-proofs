module

public import Joined.Short.Marginal
public import Joined.Tree.EmbeddedBadPool

@[expose] public section

/-! The missing density of the tree at the pair of pools `(K - L, g + L)` is `d_L`. -/

open Finset Window WindowTree WindowRanks WindowShort
open scoped BigOperators

namespace WindowFull

theorem reject_eq {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (hd : b.K + b.g = a.d)
    (D : Family a.n) {L : ℕ} (hL : L ≤ b.K) :
    density (productSlice b.m b.N (b.K - L) (b.g + L))
      (· ∉ acceptedProductSlice (insideLabel hm) (outsideLabel hm) D (b.K - L) (b.g + L)) =
        b.reject D L := by
  classical
  have h (f : Row a.n → ℕ) :=
    rank_sum_parts hm (b.K - L) (b.g + L) (by omega) f
  have e : (((b.K - L : ℕ) : ℤ) - b.K) = -(L : ℤ) := by omega
  simp only [e] at h
  have h₁ : (b.rank (-(L : ℤ))).card = (productSlice b.m b.N (b.K - L) (b.g + L)).card := by
    have := h fun _ => 1
    simpa [productSlice, card_product] using this
  have h₂ : (b.rank (-(L : ℤ)) \ D).card =
      ((productSlice b.m b.N (b.K - L) (b.g + L)).filter
        (· ∉ acceptedProductSlice (insideLabel hm) (outsideLabel hm) D (b.K - L) (b.g + L))).card := by
    have := h fun X => if X ∉ D then 1 else 0
    rw [← card_filter, filter_notMem_eq_sdiff] at this
    rw [this, card_filter, productSlice, sum_product]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    congr 1
    simp only [acceptedProductSlice, productSlice, mem_filter, mem_product, hA, hB, true_and]
    rfl
  unfold density Split.reject
  rw [h₁, h₂]

end WindowFull
