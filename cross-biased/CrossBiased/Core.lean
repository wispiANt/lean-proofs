module

public import CrossBiased.Posterior
public import CrossBiased.Reverse

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {A B : Family n} {S x y : Point n}

def Initial (S : Point n) := ∀ i ∈ S, ∀ j, j ∉ S → i < j

/-- Every point of the core can receive an exchange from anywhere. -/
def Core (S : Point n) (A : Family n) :=
  ∀ x ∈ A, ∀ i ∈ S, i ∉ x → ∀ j ∈ x, insert i (x.erase j) ∈ A

theorem initial_exists (ht : t ≤ n) : ∃ S : Point n, Initial S ∧ S.card = t := by
  let e := Fin.castLEEmb ht
  refine ⟨univ.map e,?_,by simp⟩
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  have h : t ≤ j.val := by
    by_contra! h
    exact hj (mem_map.mpr ⟨⟨j.val,h⟩,mem_univ _,Fin.ext rfl⟩)
  exact a.isLt.trans_le h

theorem first_core (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (ha : Shifted A) (hs : Initial S) (ht : S.card ≤ t) : Core S A := by
  intro x hx i hi hix j hj
  apply maximal_left hd hw
  intro y hy
  have h := hw.1 x hx y hy
  by_cases hiy : i ∈ y
  · rw [insert_inter_of_mem hiy,erase_inter,card_insert_of_notMem (by simp [hix])]
    have := card_le_card (show x ∩ y ⊆ insert j ((x ∩ y).erase j) by
      intro a ha
      by_cases he : a = j
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,ha⟩)))
    exact h.trans (this.trans (card_insert_le _ _))
  rw [insert_inter_of_notMem hiy,erase_inter]
  have hlt : (S.erase i).card < (x ∩ y).card := by
    have := card_erase_add_one hi
    omega
  obtain ⟨k,hk,hk'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hkS : k ∉ S := fun h => hk' (mem_erase.mpr
    ⟨fun e => hix (e ▸ (mem_inter.mp hk).1),h⟩)
  have h' := hw.1 _ (ha x hx i k (hs i hi k hkS) hix (mem_inter.mp hk).1) y hy
  rw [insert_inter_of_notMem hiy,erase_inter,card_erase_of_mem hk] at h'
  by_cases hj' : j ∈ x ∩ y
  · rwa [card_erase_of_mem hj']
  · rwa [erase_eq_of_notMem hj']

/-- Move a common point to each vacant core position. A common core
point remains covered by the other row, so each exchange fills one vacancy. -/
theorem vacancy_bound (hc : Cross t (A,B)) (ht : 1 ≤ t) (hs : Core S A)
    (hx : x ∈ A) (hy : y ∈ B) : t + (S \ (x ∪ y)).card ≤ (x ∩ y).card := by
  suffices ∀ k : ℕ, ∀ z ∈ A, (S \ (z ∪ y)).card = k → t+k ≤ (z ∩ y).card from
    this _ x hx rfl
  intro k
  induction k with
  | zero => exact fun z hz _ => hc z hz y hy
  | succ k ih =>
    intro z hz he
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S \ (z ∪ y)).card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (ht.trans (hc z hz y hy))
    obtain ⟨hiz,hiy⟩ := not_or.mp (fun h => (mem_sdiff.mp hi).2 (mem_union.mpr h))
    obtain ⟨hjz,hjy⟩ := mem_inter.mp hj
    have hZ := hs z hz i (mem_sdiff.mp hi).1 hiz j hjz
    have e : S \ (insert i (z.erase j) ∪ y) = (S \ (z ∪ y)).erase i := by
      ext a
      by_cases ha : a = j
      · subst a; simp [hjy]
      simp only [mem_sdiff,mem_insert,mem_union,mem_erase]
      tauto
    have h := ih _ hZ (by rw [e,card_erase_of_mem hi,he]; omega)
    rw [insert_inter_of_notMem hiy,erase_inter,card_erase_of_mem hj] at h
    omega
end CrossBiased
