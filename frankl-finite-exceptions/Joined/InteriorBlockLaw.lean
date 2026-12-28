module

public import Joined.InteriorBalance
public import Joined.OverlapRestriction

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private theorem permuted_fixed_row {m k : ℕ} (X : Finset (Fin m)) (hX : X.card = k)
    (f : Finset (Fin m) → ℝ) :
    (𝔼 e : Equiv.Perm (Fin m), f (X.map e.toEmbedding)) =
      𝔼 Y ∈ (univ : Finset (Fin m)).powersetCard k, f Y := by
  let z : Finset (Fin m) × Finset (Fin m) := (X,∅)
  have hz : z ∈ overlapOrbit m k 0 0 := by simp [overlapOrbit,z,hX,mem_powersetCard]
  have h := permutation_average_overlap_orbit hz (fun q => f q.1)
  have he : overlapOrbit m k 0 0 = ((univ : Finset (Fin m)).powersetCard k) ×ˢ {∅} := by
    ext ⟨A,B⟩
    by_cases hB : B = ∅
    · simp [overlapOrbit,hB,powersetCard_zero]
    · simp [overlapOrbit,hB,Ne.symm hB,powersetCard_zero]
  rw [he] at h
  exact h.trans (by simp [expect_eq_sum_div_card,sum_product])

/-- The union of compatible fixed-rank choices from disjoint blocks has the
prescribed ambient rank. -/
theorem balanced_rows_card {m b k : ℕ} (hb : 0 < b)
    (X : ∀ i : Fin b, (balancedBlock m b hb i).powersetCard (balancedPart k b i)) :
    ((univ : Finset (Fin b)).biUnion (fun i => (X i).val)).card = k := by
  classical
  rw [card_biUnion]
  · simpa only [(mem_powersetCard.mp (X _).property).2] using balanced_part_sum k b hb
  · intro i _ j _ hij
    exact (balanced_blocks_disjoint m b hb hij).mono
      (mem_powersetCard.mp (X i).property).1 (mem_powersetCard.mp (X j).property).1

/-- The joint block experiment has uniform ambient marginal. Within the
fixed layout each block row has its own independent uniform slice law. -/
theorem balanced_block_marginal {m b k : ℕ} (hb : 0 < b) (hk : k ≤ m)
    (f : Finset (Fin m) → ℝ) :
    (𝔼 e : Equiv.Perm (Fin m),
      𝔼 X : ∀ i : Fin b, (balancedBlock m b hb i).powersetCard (balancedPart k b i),
        f (((univ : Finset (Fin b)).biUnion fun i => (X i).val).map e.toEmbedding)) =
      𝔼 Y ∈ (univ : Finset (Fin m)).powersetCard k, f Y := by
  classical
  have hab (i : Fin b) : balancedPart k b i ≤ (balancedBlock m b hb i).card := by
    rw [balanced_block_card]
    unfold balancedPart
    have hd := Nat.div_le_div_right (c := b) hk
    have hdk := Nat.div_add_mod k b
    have hdm := Nat.div_add_mod m b
    have hmk := Nat.mod_lt k hb
    have hmm := Nat.mod_lt m hb
    by_cases hkd : k / b = m / b
    · have hm : k%b ≤ m%b := by rw [hkd] at hdk; omega
      split_ifs <;> omega
    · have hd' : k / b < m / b := lt_of_le_of_ne hd hkd
      split_ifs <;> omega
  have hn (i : Fin b) : Nonempty ((balancedBlock m b hb i).powersetCard (balancedPart k b i)) :=
    (powersetCard_nonempty.mpr (hab i)).coe_sort
  letI : Nonempty (∀ i : Fin b, (balancedBlock m b hb i).powersetCard (balancedPart k b i)) :=
    ⟨fun i => Classical.choice (hn i)⟩
  rw [expect_comm]
  simp only [permuted_fixed_row _ (balanced_rows_card hb _),Finset.expect_const univ_nonempty]

/-- Making at most one exchange in each block moves the union by at most
the number of blocks. This also bounds the sum of the exchange distances
on two independently blocked parts. -/
theorem block_union_exchange_bound {α I : Type*} [DecidableEq α] [Fintype I]
    (X Y : I → Finset α) (h : ∀ i, (X i \ Y i).card ≤ 1) :
    (((univ : Finset I).biUnion X) \ ((univ : Finset I).biUnion Y)).card ≤
      Fintype.card I := by
  classical
  have hsub : ((univ : Finset I).biUnion X) \ ((univ : Finset I).biUnion Y) ⊆
      (univ : Finset I).biUnion (fun i => X i \ Y i) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_sdiff.mp ha
    obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hix,?_⟩⟩
    exact fun hiy => hy (mem_biUnion.mpr ⟨i,hi,hiy⟩)
  calc
    _ ≤ ((univ : Finset I).biUnion (fun i => X i \ Y i)).card := card_le_card hsub
    _ ≤ ∑ i, (X i \ Y i).card := card_biUnion_le
    _ ≤ ∑ _ : I, 1 := sum_le_sum fun i _ => h i
    _ = _ := by simp

end WindowSlices
