module

public import Mathlib
public import SquareDifference.SquareFibres

@[expose] public section

/-!
# Counting decoded cycle supports

A support record consists of a vertex `m ∈ U`, a list `ds` of `ℓ - 2` signed square steps `±j²`
(`1 ≤ j ≤ B`) with nonzero displacement `|Σ ds| ≤ B²`, and a root pair `p ∈ rootPairs B (Σ ds)`.
It decodes to `S = {m} ∪ partial sums of ds from m - p.1²`. No injectivity of the decoder is assumed
and chords are not excluded: we only count the image.

For `U.card = B²` and `B = T²`, there are `B²` choices of `m`, at most `(2B)^(ℓ-2)` step lists
and at most `2^32 * T` root pairs per list, so the layer of supports of size `ℓ` has at most `(2^32 * 2^g) * T * B^ℓ` members for `3 ≤ ℓ ≤ g`.
-/

namespace Alweiss

/-- Signed square steps `±j²` with `1 ≤ j ≤ B`. -/
def sqSteps (B : ℕ) : Finset ℤ :=
  (Finset.Icc 1 B).image (fun j : ℕ => (j : ℤ) ^ 2) ∪
    (Finset.Icc 1 B).image (fun j : ℕ => -((j : ℤ) ^ 2))

theorem mem_sqSteps {B : ℕ} {z : ℤ} :
    z ∈ sqSteps B ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ B ∧ (z = (j : ℤ) ^ 2 ∨ z = -((j : ℤ) ^ 2)) := by
  simp only [sqSteps, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨j, h1, h2, Or.inl rfl⟩
    · exact ⟨j, h1, h2, Or.inr rfl⟩
  · rintro ⟨j, h1, h2, rfl | rfl⟩
    · exact Or.inl ⟨j, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨j, ⟨h1, h2⟩, rfl⟩

theorem sqSteps_card_le (B : ℕ) : (sqSteps B).card ≤ 2 * B := by
  calc (sqSteps B).card
      ≤ ((Finset.Icc 1 B).image (fun j : ℕ => (j : ℤ) ^ 2)).card +
          ((Finset.Icc 1 B).image (fun j : ℕ => -((j : ℤ) ^ 2))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 B).card + (Finset.Icc 1 B).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * B := by rw [Nat.card_Icc]; omega

/-- All lists of `n` signed square steps, built by cons over a product. -/
def stepLists (B : ℕ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n + 1 => (sqSteps B ×ˢ stepLists B n).image (fun q => q.1 :: q.2)

theorem mem_stepLists {B n : ℕ} {ds : List ℤ} :
    ds ∈ stepLists B n ↔ ds.length = n ∧ ∀ z ∈ ds, z ∈ sqSteps B := by
  induction n generalizing ds with
  | zero =>
    simp only [stepLists, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun z hz => by simp at hz⟩
    · rintro ⟨h, -⟩
      exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [stepLists, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain ⟨hl, hall⟩ := ih.mp ht
      refine ⟨by simp [hl], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hz
      · exact hall y hy
    · rintro ⟨hl, hall⟩
      cases ds with
      | nil => simp at hl
      | cons z t =>
        refine ⟨(z, t), ⟨hall z (by simp), ih.mpr ⟨by simpa using hl, ?_⟩⟩, rfl⟩
        intro y hy
        exact hall y (List.mem_cons_of_mem _ hy)

theorem stepLists_card_le (B n : ℕ) : (stepLists B n).card ≤ (2 * B) ^ n := by
  induction n with
  | zero => simp [stepLists]
  | succ n ih =>
    calc (stepLists B (n + 1)).card ≤ (sqSteps B ×ˢ stepLists B n).card := Finset.card_image_le
      _ = (sqSteps B).card * (stepLists B n).card := Finset.card_product _ _
      _ ≤ (2 * B) * (2 * B) ^ n := Nat.mul_le_mul (sqSteps_card_le B) ih
      _ = (2 * B) ^ (n + 1) := by ring

/-- Step lists retained before the fibre bound: nonzero displacement of size at most `B²`. -/
def goodLists (B n : ℕ) : Finset (List ℤ) :=
  (stepLists B n).filter (fun ds => ds.sum ≠ 0 ∧ ds.sum.natAbs ≤ B ^ 2)

theorem goodLists_card_le (B n : ℕ) : (goodLists B n).card ≤ (2 * B) ^ n :=
  (Finset.card_filter_le _ _).trans (stepLists_card_le B n)

/-- The image of all choices of `m ∈ U` and root pair for one step list. -/
def recordImage (B : ℕ) (U : Finset ℤ) (ds : List ℤ) : Finset (Finset ℤ) :=
  (U ×ˢ rootPairs B ds.sum).image
    (fun q => insert q.1 (ds.scanl (· + ·) (q.1 - (q.2.1 : ℤ) ^ 2)).toFinset)

theorem recordImage_card_le (B T : ℕ) (U : Finset ℤ) (ds : List ℤ) (hB : B = T ^ 2)
    (hne : ds.sum ≠ 0) (hle : ds.sum.natAbs ≤ B ^ 2) :
    (recordImage B U ds).card ≤ U.card * (2 ^ 32 * T) := by
  have hT4 : ds.sum.natAbs ≤ T ^ 4 := by
    calc ds.sum.natAbs ≤ B ^ 2 := hle
      _ = T ^ 4 := by rw [hB]; ring
  calc (recordImage B U ds).card ≤ (U ×ˢ rootPairs B ds.sum).card := Finset.card_image_le
    _ = U.card * (rootPairs B ds.sum).card := Finset.card_product _ _
    _ ≤ U.card * (2 ^ 32 * T) :=
        Nat.mul_le_mul_left _ ((rootPairs_card_le_divisors B _ hne).trans
          (divisors_card_le _ T (Int.natAbs_ne_zero.mpr hne) hT4))

/-- A support `S` encoded by a vertex `m ∈ U`, `ℓ - 2` signed square steps and a root pair. -/
def Encoded (B : ℕ) (U : Finset ℤ) (ℓ : ℕ) (S : Finset ℤ) : Prop :=
  ∃ m ∈ U, ∃ ds : List ℤ, ds.length = ℓ - 2 ∧
    (∀ z ∈ ds, ∃ j : ℕ, 1 ≤ j ∧ j ≤ B ∧
      (z = (j : ℤ) ^ 2 ∨ z = -((j : ℤ) ^ 2))) ∧
    ds.sum ≠ 0 ∧ ds.sum.natAbs ≤ B ^ 2 ∧
    ∃ p ∈ rootPairs B ds.sum,
      S = insert m (ds.scanl (· + ·) (m - (p.1 : ℤ) ^ 2)).toFinset

open Classical in
/-- Encoded supports inside `U` of size between 3 and `g`. -/
noncomputable def supportFamily (B : ℕ) (U : Finset ℤ) (g : ℕ) : Finset (Finset ℤ) :=
  U.powerset.filter (fun S => 3 ≤ S.card ∧ S.card ≤ g ∧ Encoded B U S.card S)

theorem mem_supportFamily {B g : ℕ} {U S : Finset ℤ} :
    S ∈ supportFamily B U g ↔ S ⊆ U ∧ 3 ≤ S.card ∧ S.card ≤ g ∧ Encoded B U S.card S := by
  simp only [supportFamily, Finset.mem_filter, Finset.mem_powerset]

/-- Every size-`ℓ` member lies in the image of a retained step list. -/
theorem layer_subset (B : ℕ) (U : Finset ℤ) (g ℓ : ℕ) :
    (supportFamily B U g).filter (fun S => S.card = ℓ) ⊆
      (goodLists B (ℓ - 2)).biUnion (recordImage B U) := by
  intro S hS
  rw [Finset.mem_filter, mem_supportFamily] at hS
  obtain ⟨⟨-, -, -, hE⟩, hcard⟩ := hS
  rw [hcard] at hE
  obtain ⟨m, hm, ds, hlen, hsteps, hne, hle, p, hp, hS⟩ := hE
  rw [Finset.mem_biUnion]
  refine ⟨ds, ?_, ?_⟩
  · rw [goodLists, Finset.mem_filter, mem_stepLists]
    exact ⟨⟨hlen, fun z hz => mem_sqSteps.mpr (hsteps z hz)⟩, hne, hle⟩
  · rw [recordImage, Finset.mem_image]
    exact ⟨(m, p), Finset.mem_product.mpr ⟨hm, hp⟩, hS.symm⟩

/-- Main result: the size-`ℓ` layer bound. At `T = t^g` this is the `hlayer` premise of `weighted_budget` with
`C = 2^32 * 2^g`. -/
theorem support_count (T B g ℓ : ℕ) (U : Finset ℤ) (hB : B = T ^ 2) (_hT : 1 ≤ T)
    (hU : U.card = B ^ 2) (hℓ : 3 ≤ ℓ) (hℓg : ℓ ≤ g) :
    ((supportFamily B U g).filter (fun S => S.card = ℓ)).card
      ≤ (2 ^ 32 * 2 ^ g) * T * B ^ ℓ := by
  calc ((supportFamily B U g).filter (fun S => S.card = ℓ)).card
      ≤ ((goodLists B (ℓ - 2)).biUnion (recordImage B U)).card :=
        Finset.card_le_card (layer_subset B U g ℓ)
    _ ≤ ∑ ds ∈ goodLists B (ℓ - 2), (recordImage B U ds).card := Finset.card_biUnion_le
    _ ≤ ∑ _ds ∈ goodLists B (ℓ - 2), U.card * (2 ^ 32 * T) := by
        apply Finset.sum_le_sum
        intro ds hds
        obtain ⟨-, hne, hle⟩ := Finset.mem_filter.mp hds
        exact recordImage_card_le B T U ds hB hne hle
    _ = (goodLists B (ℓ - 2)).card * (U.card * (2 ^ 32 * T)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * B) ^ (ℓ - 2) * (B ^ 2 * (2 ^ 32 * T)) := by
        rw [hU]
        exact Nat.mul_le_mul_right _ (goodLists_card_le B _)
    _ = 2 ^ (ℓ - 2) * (2 ^ 32 * T * B ^ ℓ) := by
        obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
    _ ≤ 2 ^ g * (2 ^ 32 * T * B ^ ℓ) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = (2 ^ 32 * 2 ^ g) * T * B ^ ℓ := by ring

end Alweiss
