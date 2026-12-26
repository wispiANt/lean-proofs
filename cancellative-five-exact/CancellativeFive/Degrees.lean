module

public import CancellativeFive.Weighted

@[expose] public section

/-! The degree recurrence from the small-order argument. -/

namespace CancellativeFive.Weighted

open Finset

/-- Upper bound for the degree of a fixed `j`-set on `t ≥ 8` vertices. -/
def D : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, j =>
    if t < 8 then (if j ≤ 2 then 4 else if j = 3 then 2 else 1)
    else (t + 1 - j) * D t j / (t + 1 - 5)

variable {V : Type*} [DecidableEq V]

/-- On eight vertices the pairs extending a fixed triple form a matching. -/
private theorem degree_eight (H : Finset (Finset V)) (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (eight : ∀ S : Finset V, S.card = 8 → (H.filter fun E => E ⊆ S).card ≤ 4)
    (T S : Finset V) (hTS : T ⊆ S) (hs : S.card = 8) :
    (H.filter fun E => T ⊆ E ∧ E ⊆ S).card ≤ D 8 T.card := by
  rw [D, ite_eq_left (by decide : 7 < 8)]
  split
  · refine le_trans (card_le_card ?_) (eight S hs)
    intro E hE
    exact mem_filter.mpr ⟨(mem_filter.mp hE).1, (mem_filter.mp hE).2.2⟩
  split
  · rename_i ht
    let L := H.filter fun E => T ⊆ E ∧ E ⊆ S
    have hd : (L : Set (Finset V)).PairwiseDisjoint (fun E => E \ T) := by
      intro E hE F hF hne
      obtain ⟨he, hte, _⟩ := mem_filter.mp hE
      obtain ⟨hf, htf, _⟩ := mem_filter.mp hF
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxe, hxt⟩ := mem_sdiff.mp hx
      have hi : insert x T ⊆ E ∩ F :=
        insert_subset (mem_inter.mpr ⟨hxe, (mem_sdiff.mp hy).1⟩) (subset_inter hte htf)
      apply hne (hu E he F hf _)
      simpa [card_insert_of_notMem hxt, ht] using card_le_card hi
    have hb : L.biUnion (fun E => E \ T) ⊆ S \ T := by
      intro x hx
      obtain ⟨E, hE, hx⟩ := mem_biUnion.mp hx
      obtain ⟨hxe, hxt⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hE).2.2 hxe, hxt⟩
    have h := card_le_card hb
    rw [card_biUnion hd, card_sdiff_of_subset hTS, hs, ht, sum_const_nat (m := 2)] at h
    · change L.card ≤ 2
      omega
    · intro E hE
      obtain ⟨he, hte, _⟩ := mem_filter.mp hE
      rw [card_sdiff_of_subset hte, hc.1 E he, ht]
  · apply card_le_one.mpr
    intro E hE F hF
    obtain ⟨he, hte, _⟩ := mem_filter.mp hE
    obtain ⟨hf, htf, _⟩ := mem_filter.mp hF
    exact hu E he F hf (le_trans (by omega) (card_le_card (subset_inter hte htf)))

/-- Count incidences of an edge through `T` with a deleted point outside it. -/
private theorem degree_delete (H : Finset (Finset V)) (hc : Canc H)
    (T S : Finset V) :
    (H.filter fun E => T ⊆ E ∧ E ⊆ S).card * (S.card - 5) =
      ∑ x ∈ S \ T, (H.filter fun E => T ⊆ E ∧ E ⊆ S.erase x).card := by
  let L := H.filter fun E => T ⊆ E ∧ E ⊆ S
  have hf (x : V) : (H.filter fun E => T ⊆ E ∧ E ⊆ S.erase x) =
      L.filter (fun E => x ∉ E) := by
    ext E
    simp only [L, mem_filter, subset_erase, and_assoc]
  simp_rw [hf, card_filter (fun E : Finset V => _ ∉ E) L]
  rw [sum_comm]
  symm
  apply sum_const_nat
  intro E hE
  obtain ⟨he, hte, hes⟩ := mem_filter.mp hE
  have ha : (S \ T).filter (fun x => x ∉ E) = S \ E := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mt (@hte x) h.2⟩, h.2⟩⟩
  rw [← card_filter, ha, card_sdiff_of_subset hes, hc.1 E he]

/-- The recurrence applies on all orders from eight onward. -/
theorem degree_le_D [Fintype V] (H : Finset (Finset V)) (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (eight : ∀ S : Finset V, S.card = 8 → (H.filter fun E => E ⊆ S).card ≤ 4)
    (ht : 8 ≤ Fintype.card V) (T : Finset V) (_hT : T.card ≤ 5) :
    (H.filter fun E => T ⊆ E).card ≤ D (Fintype.card V) T.card := by
  have aux (t : ℕ) (h : 8 ≤ t) (S : Finset V) (hTS : T ⊆ S) (hs : S.card = t) :
      (H.filter fun E => T ⊆ E ∧ E ⊆ S).card ≤ D t T.card := by
    induction t, h using Nat.le_induction generalizing S with
    | base => exact degree_eight H hc hu eight T S hTS hs
    | succ t h ih =>
      rw [D, ite_eq_right (Nat.not_lt.mpr h)]
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have heq := degree_delete H hc T S
      rw [hs] at heq
      rw [heq]
      calc
        _ ≤ ∑ _x ∈ S \ T, D t T.card := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
          exact ih (S.erase x) (subset_erase.mpr ⟨hTS, hxT⟩)
            (by rw [card_erase_of_mem hxS, hs, Nat.add_sub_cancel])
        _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hTS, hs]
  simpa using aux _ ht univ (subset_univ T) card_univ

end CancellativeFive.Weighted
