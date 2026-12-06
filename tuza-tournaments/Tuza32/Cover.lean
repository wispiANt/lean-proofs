module

public import Tuza32.TheoremA

@[expose] public section

/-! A balanced bipartition gives a transitive-triangle cover: keep the arcs internal to either part.
Every triple of distinct vertices has two vertices in the same part. -/

open Finset
open scoped Classical

namespace Tuza32

variable {n : ℕ}

/-- A set of genuine tournament arcs meeting every transitive triangle.
As in `arcs`, a non-diagonal unordered pair identifies the unique arc on that pair. -/
def IsCover (adj : Fin n → Fin n → Prop) (C : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ C, ¬ e.IsDiag) ∧ ∀ t, TT adj t → ∃ e ∈ arcs t, e ∈ C

/-- `τ(T) ≤ m` for every tournament `T` on `s` vertices. -/
def TauUB (s m : ℕ) : Prop :=
  ∀ adj : Fin s → Fin s → Prop, IsTournament adj →
    ∃ C : Finset (Sym2 (Fin s)), IsCover adj C ∧ C.card ≤ m

private lemma balanced_choose (n : ℕ) :
    (n / 2).choose 2 + (n - n / 2).choose 2 = (n - 1) ^ 2 / 4 := by
  have twice_choose (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq k 1).symm
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · cases k with
    | zero => decide
    | succ k =>
      rw [show 2 * (k + 1) / 2 = k + 1 by omega,
        show 2 * (k + 1) - (k + 1) = k + 1 by omega,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 by ring]
      have := twice_choose k
      omega
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show 2 * k + 1 - 1 = 2 * k by omega, show (2 * k) ^ 2 = 4 * (k * k) by ring]
    have hk := twice_choose k
    rw [Nat.add_mul, one_mul] at hk
    have hs : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- Every tournament has a TT3 cover of size at most `⌊(n - 1)^2 / 4⌋`. -/
theorem tauUB (n : ℕ) : TauUB n ((n - 1) ^ 2 / 4) := by
  intro adj hT
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := n / 2) (by simp; omega)
  let inside (S : Finset (Fin n)) := S.offDiag.image Sym2.mk.uncurry
  have edge {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
      s(x, y) ∈ inside S := mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩, rfl⟩
  refine ⟨inside A ∪ inside Aᶜ, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he <;>
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he <;>
      exact Sym2.mk_isDiag_iff.not.2 (mem_offDiag.1 hab).2.2
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨hab, hbc, hac⟩ := TT.ne hT ht
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · exact ⟨s(a, b), by simp [arcs], mem_union_left _ (edge ha hb hab)⟩
    · by_cases hc : c ∈ A
      · exact ⟨s(a, c), by simp [arcs], mem_union_left _ (edge ha hc hac)⟩
      · exact ⟨s(b, c), by simp [arcs], mem_union_right _
          (edge (mem_compl.2 hb) (mem_compl.2 hc) hbc)⟩
    · by_cases hc : c ∈ A
      · exact ⟨s(b, c), by simp [arcs], mem_union_left _ (edge hb hc hbc)⟩
      · exact ⟨s(a, c), by simp [arcs], mem_union_right _
          (edge (mem_compl.2 ha) (mem_compl.2 hc) hac)⟩
    · exact ⟨s(a, b), by simp [arcs], mem_union_right _
        (edge (mem_compl.2 ha) (mem_compl.2 hb) hab)⟩
  · apply (card_union_le _ _).trans
    simp only [inside, Sym2.card_image_offDiag, card_compl, Fintype.card_fin, hA]
    exact (balanced_choose n).le

/-- The packing lower bound `P(n)` for `n ≥ 4` implies `τ(T) ≤ 2ν(T)`.
A cover and a packing witnessing the inequality are returned directly, without defining extrema. -/
theorem tau_le_two_nu (n : ℕ)
    (hP : 4 ≤ n → NuLB n (((n - 1) ^ 2 / 4 + 1) / 2))
    (adj : Fin n → Fin n → Prop) (hT : IsTournament adj) :
    ∃ (C : Finset (Sym2 (Fin n))) (P : Finset (Fin n × Fin n × Fin n)),
      IsCover adj C ∧ IsPacking adj P ∧ C.card ≤ 2 * P.card := by
  obtain ⟨C, hC, hCc⟩ := tauUB n adj hT
  by_cases hn : 4 ≤ n
  · obtain ⟨P, hPack, hPc⟩ := hP hn adj hT
    exact ⟨C, P, hC, hPack, by omega⟩
  · by_cases ht : ∃ t, TT adj t
    · obtain ⟨t, ht⟩ := ht
      have hs : (n - 1) ^ 2 / 4 ≤ 1 := by
        interval_cases n <;> decide
      refine ⟨C, {t}, hC, ⟨?_, ?_⟩, ?_⟩
      · simpa using ht
      · simp
      · simp; omega
    · refine ⟨∅, ∅, ⟨by simp, ?_⟩, ⟨by simp, by simp⟩, by simp⟩
      exact fun t h => (ht ⟨t, h⟩).elim

end Tuza32
