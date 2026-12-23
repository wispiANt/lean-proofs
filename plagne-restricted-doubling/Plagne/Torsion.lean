module

public import Plagne.Transfer
public import Mathlib.Data.Nat.Factors
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-! # Elements of order at most two in a finite subgroup -/

open Finset
open scoped Pointwise Classical

namespace Plagne

variable {G : Type*} [AddCommGroup G]

lemma natCard_eq_card [Finite G] {H : AddSubgroup G} {K : Finset G} (hK : ∀ g, g ∈ K ↔ g ∈ H) :
    Nat.card H = #K := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype K hK

/-- The subgroup of elements of `H` killed by two. -/
def tors2 (H : AddSubgroup G) : AddSubgroup G where
  carrier := {g | g ∈ H ∧ g + g = 0}
  zero_mem' := ⟨H.zero_mem, add_zero 0⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.add_mem ha hb, ?_⟩
    have : a + b + (a + b) = (a + a) + (b + b) := by abel
    rw [this, ha', hb', add_zero]
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.neg_mem ha, ?_⟩
    rw [← neg_add, ha', neg_zero]

lemma torsion_facts [Finite G] {H : AddSubgroup G} {K : Finset G} (hK : ∀ g, g ∈ K ↔ g ∈ H) :
    1 ≤ #(K.filter fun g => g + g = 0) ∧ (2 ∣ #K → 2 ≤ #(K.filter fun g => g + g = 0)) ∧
      ((¬ ∃ i, #K = 2 ^ i) → 3 * #(K.filter fun g => g + g = 0) ≤ #K) := by
  have hT : ∀ g, g ∈ K.filter (fun g => g + g = 0) ↔ g ∈ tors2 H := by
    intro g; rw [mem_filter, hK]; rfl
  have cT := natCard_eq_card hT
  have cH := natCard_eq_card hK
  refine ⟨?_, ?_, ?_⟩
  · apply card_pos.mpr
    exact ⟨0, (hT 0).mpr (tors2 H).zero_mem⟩
  · intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := H) 2 (cH ▸ h2)
    have g0 : (g : G) ≠ 0 := by
      intro h
      have : g = 0 := Subtype.ext h
      rw [this, addOrderOf_zero] at hg; omega
    have gg : (g : G) + g = 0 := by
      have := addOrderOf_nsmul_eq_zero g
      rw [hg, two_nsmul] at this
      exact congrArg Subtype.val this
    have : ({0, (g : G)} : Finset G) ⊆ K.filter (fun g => g + g = 0) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hT 0).mpr (tors2 H).zero_mem
      · exact (hT _).mpr ⟨g.2, gg⟩
    have := card_le_card this
    rw [card_pair g0.symm] at this
    exact this
  · intro hk
    have le : tors2 H ≤ H := fun g hg => hg.1
    obtain ⟨r, hr⟩ := AddSubgroup.card_dvd_of_le le
    rw [cT, cH] at hr
    -- the order of `tors2 H` is a power of two
    have pw : ∃ i, #(K.filter fun g => g + g = 0) = 2 ^ i := by
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by
        have := card_pos.mpr (⟨0, (hT 0).mpr (tors2 H).zero_mem⟩ :
          (K.filter fun g => g + g = 0).Nonempty); omega) ?_⟩
      intro p hp hpd
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := tors2 H) p (cT ▸ hpd)
      have : addOrderOf g ∣ 2 := by
        apply addOrderOf_dvd_of_nsmul_eq_zero
        rw [two_nsmul]; exact Subtype.ext g.2.2
      rw [hg] at this
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    obtain ⟨i, hi⟩ := pw
    rw [hi] at hr ⊢
    have kpos : 0 < #K := by rw [← cH]; exact Nat.card_pos
    rcases Nat.lt_or_ge r 3 with h | h
    · interval_cases r
      · rw [mul_zero] at hr; omega
      · exact absurd ⟨i, by rw [hr, mul_one]⟩ hk
      · exact absurd ⟨i + 1, by rw [hr, pow_succ]⟩ hk
    · rw [hr, mul_comm 3]; exact Nat.mul_le_mul_left _ h

end Plagne
