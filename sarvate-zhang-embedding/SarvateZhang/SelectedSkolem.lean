module

public import SarvateZhang.DisjointTriangles
public import SarvateZhang.EmptyLayer
import all SarvateZhang.EmptyLayer

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- The classes of a chosen set of Skolem developments. -/
def selectedSkolemClasses (r : ℕ) (a : ℕ → ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Q ×ˢ Finset.range 3).image fun p => skolemTri r a p.1 p.2

def selectedSkolemBlocks (n r : ℕ) [NeZero n] (a : ℕ → ℕ) (Q : Finset ℕ) : Blocks (ZMod n) :=
  ∑ d ∈ Q, devTriple (d : ZMod n) ((r + a d : ℕ) : ZMod n)

theorem selectedSkolemClasses_mono {r : ℕ} {a : ℕ → ℕ} {Q R : Finset ℕ} (h : Q ⊆ R) :
    selectedSkolemClasses r a Q ⊆ selectedSkolemClasses r a R :=
  Finset.image_subset_image (Finset.product_subset_product h (fun _ h => h))

theorem selectedSkolemClasses_card {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    {Q : Finset ℕ} (hQ : Q ⊆ Finset.Icc 1 r) :
    (selectedSkolemClasses r a Q).card = 3 * Q.card := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => skolemTri r a p.1 p.2) (Q ×ˢ Finset.range 3 : Finset (ℕ × ℕ)) :=
    (skolemTri_injOn ha).mono (fun p hp =>
      Finset.mem_coe.mpr ((Finset.product_subset_product hQ (fun _ h => h)) (Finset.mem_coe.mp hp)))
  rw [selectedSkolemClasses, Finset.card_image_of_injOn hi, Finset.card_product, Finset.card_range, Nat.mul_comm]

theorem selectedSkolemClasses_disjoint {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    {Q R : Finset ℕ} (hQ : Q ⊆ Finset.Icc 1 r) (hR : R ⊆ Finset.Icc 1 r)
    (hd : Disjoint Q R) : Disjoint (selectedSkolemClasses r a Q) (selectedSkolemClasses r a R) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro d h₁ h₂
  obtain ⟨⟨i, t⟩, hi, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨⟨j, u⟩, hj, h⟩ := Finset.mem_image.mp h₂
  have hi' := Finset.mem_product.mp hi
  have hj' := Finset.mem_product.mp hj
  have he := skolemTri_injOn ha (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hR hj'.1, hj'.2⟩))
    (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hQ hi'.1, hi'.2⟩)) h
  exact hd hi'.1 ((congrArg Prod.fst he) ▸ hj'.1)

theorem selectedSkolem_isTripleSystem {n r : ℕ} [NeZero n] {a : ℕ → ℕ} {Q : Finset ℕ}
    (ha : IsSkolemTriples r a) (hr : 3 * r + 1 < n) (hQ : Q ⊆ Finset.Icc 1 r) :
    IsTripleSystem (selectedSkolemBlocks n r a Q) := by
  apply isTripleSystem_sum
  intro d hd
  obtain ⟨h0, h1, h2, h3⟩ := skolem_facts (n := n) ha hr (hQ hd)
  exact isTripleSystem_devTriple h0 h1 (by rw [h2]; exact h3)

theorem selectedSkolem_counts {n r : ℕ} [NeZero n] {a : ℕ → ℕ} {Q : Finset ℕ}
    (ha : IsSkolemTriples r a) (hr : 3 * r + 1 < n) (hQ : Q ⊆ Finset.Icc 1 r)
    {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (selectedSkolemBlocks n r a Q) x y =
      ∑ d ∈ selectedSkolemClasses r a Q, diffCount (d : ZMod n) x y := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => skolemTri r a p.1 p.2) (Q ×ˢ Finset.range 3 : Finset (ℕ × ℕ)) :=
    (skolemTri_injOn ha).mono (fun p hp =>
      Finset.mem_coe.mpr ((Finset.product_subset_product hQ (fun _ h => h)) (Finset.mem_coe.mp hp)))
  rw [selectedSkolemBlocks, pairMultiplicity_sum, selectedSkolemClasses, Finset.sum_image hi, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨h0, h1, h2, h3⟩ := skolem_facts (n := n) ha hr (hQ hd)
  rw [pairMultiplicity_devTriple h0 h1 (by rw [h2]; exact h3) hxy, h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, skolemTri_zero,
    skolemTri_one, skolemTri_two]

/-- Excluding three specified difference classes removes at most three
Skolem developments. -/
theorem exists_selectedSkolem_avoiding_three {r b : ℕ} {a : ℕ → ℕ}
    (ha : IsSkolemTriples r a) (hb : b + 3 ≤ r) :
    ∃ Q ⊆ Finset.Icc 1 r, Q.card = b ∧ Disjoint (selectedSkolemClasses r a Q) ({1,2,3} : Finset ℕ) := by
  classical
  let R := Finset.Icc 1 r
  let L : Finset ℕ := {1, 2, 3}
  let bad := (R ×ˢ Finset.range 3).filter fun p => skolemTri r a p.1 p.2 ∈ L
  let C := bad.image Prod.fst
  have hbad : bad.card ≤ 3 := by
    have hcard := Finset.card_image_of_injOn (s := bad)
      ((skolemTri_injOn ha).mono fun _ hp => Finset.mem_coe.mpr (Finset.mem_filter.mp hp).1)
    rw [← hcard]
    have hs : bad.image (fun p => skolemTri r a p.1 p.2) ⊆ L := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hs).trans (by decide)
  have hC : C.card ≤ 3 := Finset.card_image_le.trans hbad
  have hCR : C ⊆ R := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hh : b ≤ (R \ C).card := by
    rw [Finset.card_sdiff_of_subset hCR, show R.card = r by simp [R, Nat.card_Icc]]
    omega
  obtain ⟨Q, hQ, hqc⟩ := Finset.exists_subset_card_eq hh
  refine ⟨Q, hQ.trans Finset.sdiff_subset, hqc, ?_⟩
  rw [Finset.disjoint_left]
  intro d hd hL
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  have hp' := Finset.mem_product.mp hp
  have hr := Finset.mem_sdiff.mp (hQ hp'.1)
  exact hr.2 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hr.1, hp'.2⟩, hL⟩, rfl⟩)

#print axioms selectedSkolem_counts
#print axioms exists_selectedSkolem_avoiding_three

end SarvateZhang
