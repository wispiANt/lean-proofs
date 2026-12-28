module

public import Joined.Location.NestedRanks
public import Joined.Window.Ranks

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Conditional means of a shifted test increase with the number of ones
in an upper interval. -/
theorem shifted_two_part_mean_step {L d : ℕ} (m k l : ℕ) (hsize : (k+1)+l = d)
    (hk : k+1 ≤ (initialSegment L m).card) (hl : l+1 ≤ (initialSegment L m)ᶜ.card)
    (g : Test L) (hg : ShiftedTest (d := d) g) :
    let A := initialSegment L m
    let B := Aᶜ
    smean A (k+1) (fun U => smean B l (fun V => g (U ∪ V))) ≤
      smean A k (fun U => smean B (l+1) (fun V => g (U ∪ V))) := by
  intro A B
  apply _root_.Location.nested_rank_means_le A B k l hk hl (fun U V => g (U ∪ V))
  intro U hU V hV U' hU' V' hV'
  obtain ⟨hUA,hUk⟩ := mem_powersetCard.mp hU
  obtain ⟨hVB,hVl⟩ := mem_powersetCard.mp hV
  obtain ⟨hUu,hUk'⟩ := mem_powersetCard.mp hU'
  obtain ⟨hVv,hVl'⟩ := mem_powersetCard.mp hV'
  have hcU : (U \ U').card = 1 := by rw [card_sdiff_of_subset hUu,hUk,hUk']; omega
  have hcV : (V \ V').card = 1 := by rw [card_sdiff_of_subset hVv,hVl,hVl']; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hcU
  obtain ⟨y,hy⟩ := card_eq_one.mp hcV
  have hx' := mem_sdiff.mp (show x ∈ U \ U' by rw [hx]; simp)
  have hy' := mem_sdiff.mp (show y ∈ V \ V' by rw [hy]; simp)
  have hxA := hUA hx'.1
  have hyB : y ∉ A := mem_compl.mp (hVB hy'.1)
  have hxy : x < y := by
    have hxv := mem_initialSegment.mp hxA
    have hyv : m ≤ y.val := le_of_not_gt (fun h => hyB (mem_initialSegment.mpr h))
    exact hxv.trans_le hyv
  have hxU : x ∈ U ∪ V' := mem_union_left _ hx'.1
  have hyU : y ∉ U ∪ V' := fun h => (mem_union.mp h).elim (fun h => hyB (hUA h)) hy'.2
  have hdis : Disjoint U V' := disjoint_compl_right.mono hUA (hVv.trans hVB)
  have hmem : U ∪ V' ∈ slice L d := by rw [mem_slice,card_union_of_disjoint hdis,hUk,hVl',hsize]
  have hShift := hg.2 _ hmem _ hxU _ hyU hxy
  have hU'Eq : U.erase x = U' := by
    ext z
    simp only [mem_erase]
    constructor
    · intro h
      by_contra hh
      have hz := mem_sdiff.mpr ⟨h.2,hh⟩
      rw [hx,mem_singleton] at hz
      exact h.1 hz
    · exact fun hz => ⟨fun hz' => hx'.2 (hz' ▸ hz),hUu hz⟩
  have hV'Eq : insert y V' = V := by
    ext z
    simp only [mem_insert]
    constructor
    · exact fun h => h.elim (fun e => e ▸ hy'.1) (fun h => hVv h)
    · intro h
      by_cases hz : z ∈ V'
      · exact Or.inr hz
      · have hz' := mem_sdiff.mpr ⟨h,hz⟩
        rw [hy,mem_singleton] at hz'
        exact Or.inl hz'
  have hxV : x ∉ V' := fun hx' => (mem_compl.mp (hVB (hVv hx'))) hxA
  rw [rightShift, erase_union_distrib, erase_eq_of_notMem hxV, hU'Eq,
    ← union_insert, hV'Eq] at hShift
  exact hShift

end Window.Location
