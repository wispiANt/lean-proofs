module

public import CancellativeFive.Eventual
public import CancellativeFive.ExactBasic

@[expose] public section

namespace CancellativeFive

open Finset Weighted

/-- The strict integer lemma, at a fixed total weight. -/
def StrictAt (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}, Canc H → U4 H →
    6 ≤ Fintype.card V → ∀ a : V → ℕ, (∀ i, 0 < a i) → ∑ i, a i = n →
      (∑ E ∈ H, ∏ i ∈ E, a i) < P n

variable {n : ℕ} {H : Finset (Finset (Fin n))} {a : Fin n → ℕ}

/-- Pair coverage is required only in the ambient family. -/
theorem support_le_five (hs : StrictAt n) (ha : Adm n H a) (hv : P n ≤ ival H a)
    (cov : ∀ i ∈ nsupp a, ∀ j ∈ nsupp a, i ≠ j → ∃ E ∈ H, i ∈ E ∧ j ∈ E) :
    (nsupp a).card ≤ 5 := by
  by_contra! ht
  let S := nsupp a
  have hu : U4 (restr H S) := u4_restr fun _ he _ hf => four_unique ha.1 cov he hf
  have pos (i : S) : 0 < a i := Nat.pos_of_ne_zero (mem_filter.mp i.property).2
  have sm : ∑ i : S, a i = n := by
    change ∑ i ∈ S.attach, a i = n
    rw [sum_attach]
    exact (sum_subset (subset_univ _) fun k _ hk => by simpa [S, nsupp] using hk).trans ha.2
  have lt := hs (canc_restr ha.1 S) hu (by simp [S]; omega) (fun i => a i) pos sm
  apply (not_lt_of_ge hv)
  refine lt_of_eq_of_lt ?_ lt
  unfold ival restr
  rw [sum_image fun A hA B hB h =>
    pre_inj (mem_filter.mp hA).2 (mem_filter.mp hB).2 h]
  rw [← sum_filter_of_ne (p := fun E => E ⊆ S) (fun E _ h => by
    by_contra hn
    obtain ⟨k,hk,hks⟩ := not_subset.mp hn
    exact h (prod_eq_zero hk (by simpa [S, nsupp] using hks)))]
  refine sum_congr rfl fun E he => ?_
  have eq := pre_map (mem_filter.mp he).2
  conv_lhs => rw [← eq]
  rw [prod_map]
  rfl

theorem weighted_integer_upper (hs : StrictAt n) (hn : 1 ≤ n) (ha : Adm n H a) :
    ival H a ≤ P n := by
  obtain ⟨B,b,ho⟩ := exists_opt hn
  refine (ho.2.1 H a ha).trans ?_
  rcases le_total (ival B b) (P n) with h|h
  · exact h
  exact small_case ho.1.1 ho.1.2 (support_le_five hs ho.1 h
    fun _ hi _ hj hij => opt_cover ho hij hi hj)

theorem size_of_strict (hs : StrictAt n) : ex₅ n = P n := by
  by_cases hn : 1 ≤ n
  · obtain ⟨B,hB,h⟩ := attained n
    refine le_antisymm ?_ (balanced n)
    rw [h]
    simpa [ival] using weighted_integer_upper hs hn (H := B) (a := fun _ => 1) ⟨hB, by simp⟩
  exact (exact_le_five (by omega : n ≤ 5)).1

end CancellativeFive
