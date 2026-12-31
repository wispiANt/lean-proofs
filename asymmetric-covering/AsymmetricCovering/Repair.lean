module
public import AsymmetricCovering.Minimum
public import AsymmetricCovering.Lift

/-! Repair leaves the missed prefix unchanged. -/
public section
namespace AsymmetricCovering
open Finset

/-- Word pairs encode disjoint prefix and suffix coordinates. -/
theorem suffix_repair {n k R : ℕ} (C B : Finset (Word n))
    (good : ∀ x ∉ B, ∃ c ∈ C, x ⊆ c ∧ (c \ x).card ≤ R) :
    ∃ W : Finset (Word n × Word k),
      W.card ≤ C.card * 2^k + B.card * D k R ∧
      ∀ x : Word n, ∀ y : Word k, ∃ z ∈ W,
        x ⊆ z.1 ∧ y ⊆ z.2 ∧ (z.1 \ x).card + (z.2 \ y).card ≤ R := by
  obtain ⟨S,hS,hs⟩ := minimum_exists k R
  refine ⟨(C ×ˢ univ) ∪ (B ×ˢ S), ?_, ?_⟩
  · apply (card_union_le _ _).trans
    simp [hs, Word]
  intro x y
  by_cases h : x ∈ B
  · obtain ⟨d,hd,hy,hdy⟩ := hS y
    exact ⟨(x,d), mem_union_right _ (mem_product.mpr ⟨h,hd⟩), Subset.rfl,hy,by simpa⟩
  · obtain ⟨c,hc,hx,hcx⟩ := good x h
    exact ⟨(c,y), mem_union_left _ (mem_product.mpr ⟨hc,mem_univ _⟩),hx,Subset.rfl,by simpa⟩

/-- Count missed pairs before conditioning on parity. The witness set
may depend arbitrarily on the prefix. All sums are unnormalized. -/
theorem missed_sum {X I : Type} [Fintype X] [Fintype I]
    (p : X → I → ℝ) (hp : ∀ x i, 0 ≤ p x i) (hu : ∀ x i, p x i ≤ 1)
    (loss outer : X → ℝ) (S : X → Finset I)
    (h : ∀ x, loss x ≤ outer x + (1 - ∏ i ∈ S x, p x i)) :
    ∑ x, loss x ≤ (∑ x, outer x) + ∑ i, ∑ x, (1 - p x i) := by
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  exact sum_le_sum fun x _ => (h x).trans
    (add_le_add_right (missing_all (p x) (hp x) (hu x) (S x)) _)

end AsymmetricCovering
