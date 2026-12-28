module

public import Joined.ShiftedOrder

@[expose] public section

open Finset Window WindowSlices
open scoped BigOperators

namespace WindowTree

private theorem disjointPair_iterated {n k l : ℕ} (f : Row n × Row n → ℝ) :
    (𝔼 XY ∈ (slice n k ×ˢ slice n l).filter (fun XY => Disjoint XY.1 XY.2), f XY) =
      𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, f (X, Y) := by
  classical
  let S := slice n k
  let T := (slice n k ×ˢ slice n l).filter (fun XY => Disjoint XY.1 XY.2)
  let F (X : Row n) := T.filter (fun XY => XY.1 = X)
  have hmaps (X : Row n) (hX : X ∈ S) (Y : Row n) (hY : Y ∈ Xᶜ.powersetCard l) :
      (X, Y) ∈ F X := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hY
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hX,
      mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩, subset_compl_iff_disjoint_left.mp hsub⟩, rfl⟩
  have hback (X : Row n) (XY : Row n × Row n) (hXY : XY ∈ F X) :
      XY.2 ∈ Xᶜ.powersetCard l := by
    obtain ⟨hT, hfst⟩ := mem_filter.mp hXY
    obtain ⟨hprod, hd⟩ := mem_filter.mp hT
    exact mem_powersetCard.mpr
      ⟨hfst ▸ subset_compl_iff_disjoint_left.mpr hd, (mem_powersetCard.mp (mem_product.mp hprod).2).2⟩
  have hleft (X : Row n) (hX : X ∈ S) : (F X).card = (n - k).choose l := by
    have hc : Xᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hX).2]
    rw [← hc, ← card_powersetCard]
    exact card_bij' (fun XY _ => XY.2) (fun Y _ => (X, Y))
      (hback X) (hmaps X hX) (fun XY h => Prod.ext (mem_filter.mp h).2.symm rfl) (fun _ _ => rfl)
  have hright (XY : Row n × Row n) (hXY : XY ∈ T) :
      S.filter (fun X => XY.1 = X) = {XY.1} := by
    have hX := (mem_product.mp (mem_filter.mp hXY).1).1
    ext X
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hX, h.symm⟩⟩
  have h := expect_regular_incidence S T (fun X XY => XY.1 = X)
    hleft (fun XY hXY => by rw [hright XY hXY, card_singleton]) (fun _ XY => f XY)
  have havg (X : Row n) (hX : X ∈ S) :
      (𝔼 XY ∈ F X, f XY) = 𝔼 Y ∈ Xᶜ.powersetCard l, f (X, Y) := by
    refine expect_bij' (fun XY _ => XY.2) (fun Y _ => (X, Y))
      (hback X) (hmaps X hX) (fun XY hy => Prod.ext (mem_filter.mp hy).2.symm rfl)
      (fun _ _ => rfl) ?_
    intro XY hy
    exact congrArg f (Prod.ext (mem_filter.mp hy).2 rfl)
  calc
    (𝔼 XY ∈ T, f XY) = 𝔼 XY ∈ T, 𝔼 X ∈ S.filter (fun X => XY.1 = X), f XY :=
      expect_congr rfl fun XY hXY => by rw [hright XY hXY, expect_singleton]
    _ = 𝔼 X ∈ S, 𝔼 XY ∈ F X, f XY := h.symm
    _ = _ := expect_congr rfl havg

/-- Negative correlation on the shared two-part disjoint row experiment.
The sorted-order input in slices is obtained by a chain of right shifts. -/
theorem disjoint_product_correlation_sizes {m n k l k₂ l₂ : ℕ}
    (hm : k + k₂ ≤ m) (hn : l + l₂ ≤ n) (f g : RowPair m n → ℝ)
    (hf : PartIncreasing k l f) (hg : PartIncreasing k₂ l₂ g) :
    expectation (disjointRowPairs m n k l k₂ l₂) (fun XY => f XY.1 * g XY.2) ≤
      expectation (productSlice m n k l) f * expectation (productSlice m n k₂ l₂) g := by
  have liftL {k l : ℕ} (F : RowPair m n → ℝ) (hF : PartIncreasing k l F)
      {X Y : Slice m k} (h : SortedLE X Y) (Z : Row n) (hZ : Z ∈ slice n l) :
      F (X.val, Z) ≤ F (Y.val, Z) :=
    sorted_monotone_of_rightShift (fun W => F (W, Z))
      (fun W hW x hx y hy hlt => hF.1 (W, Z) (mem_product.mpr ⟨hW, hZ⟩) x hx y hy hlt) h
  have liftR {k l : ℕ} (F : RowPair m n → ℝ) (hF : PartIncreasing k l F)
      (X : Row m) (hX : X ∈ slice m k) {Y Z : Slice n l} (h : SortedLE Y Z) :
      F (X, Y.val) ≤ F (X, Z.val) :=
    sorted_monotone_of_rightShift (fun W => F (X, W))
      (fun W hW x hx y hy hlt => hF.2 (X, W) (mem_product.mpr ⟨hX, hW⟩) x hx y hy hlt) h
  have hcov := disjoint_ordered_correlation_prod hm hn (fun X Y => f (X, Y)) (fun X Y => g (X, Y))
    (fun _ _ h Z hz => liftL f hf h Z hz) (fun X hx _ _ h => liftR f hf X hx h)
    (fun _ _ h Z hz => liftL g hg h Z hz) (fun X hx _ _ h => liftR g hg X hx h)
  have hleft :
      (𝔼 XY ∈ disjointRowPairs m n k l k₂ l₂, f XY.1 * g XY.2) =
        𝔼 X₁ ∈ slice m k, 𝔼 Y₁ ∈ X₁ᶜ.powersetCard k₂,
        𝔼 X₂ ∈ slice n l, 𝔼 Y₂ ∈ X₂ᶜ.powersetCard l₂, f (X₁, X₂) * g (Y₁, Y₂) := by
    rw [pairExpectation_rearrange_sizes, disjointPair_iterated]
    refine expect_congr rfl fun X _ => expect_congr rfl fun Y _ => ?_
    rw [disjointPair_iterated]
  simp only [expectation, ← expect_eq_sum_div_card, hleft, productSlice, expect_product]
  exact hcov

theorem disjoint_product_correlation_same {m n k l : ℕ}
    (hm : k + k ≤ m) (hn : l + l ≤ n) (f g : RowPair m n → ℝ)
    (hf : PartIncreasing k l f) (hg : PartIncreasing k l g) :
    expectation (disjointRowPairs m n k l k l) (fun XY => f XY.1 * g XY.2) ≤
      expectation (productSlice m n k l) f * expectation (productSlice m n k l) g :=
  disjoint_product_correlation_sizes hm hn f g hf hg

end WindowTree
