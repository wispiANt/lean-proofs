module

public import Myers.Families

@[expose] public section

namespace Myers.Three
open Finset
variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]

def free (m : ℕ) (W : Finset (Fin n)) :=
  (powersetCard m W).filter (fun s => ∀ x ∈ s, ∀ y ∈ s, ¬r x y)

def source (W : Finset (Fin n)) (u : Fin n) := ∀ v ∈ W, ¬r v u

def Acyclic := ∀ W : Finset (Fin n), W.Nonempty → ∃ u ∈ W, source r W u

theorem free_step (W : Finset (Fin n)) (u : Fin n) (hu : u ∈ W) (h0 : source r W u)
    (j : ℕ) :
    #(free r (j+1) (W.erase u)) +
      #(free r j {x ∈ W.erase u | ¬ r u x}) ≤ #(free r (j+1) W) := by
  let S := free r (j+1) W
  rw [← card_filter_add_card_filter_not (s := S) (fun s => u ∉ s)]
  apply Nat.add_le_add
  · apply card_le_card
    intro s hs
    obtain ⟨hc,hr⟩ := mem_filter.mp hs
    obtain ⟨hsub,he⟩ := mem_powersetCard.mp hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hsub.trans (erase_subset _ _),he⟩,hr⟩, fun h => (mem_erase.mp (hsub h)).1 rfl⟩
  · have info (s) (hs : s ∈ free r j {x ∈ W.erase u | ¬ r u x}) :
        u ∉ s ∧ s ⊆ W ∧ ∀ v ∈ s, ¬ r u v := by
      have he := (mem_powersetCard.mp (mem_filter.mp hs).1).1
      exact ⟨fun h => (mem_erase.mp (mem_filter.mp (he h)).1).1 rfl,
        fun _ h => (mem_erase.mp (mem_filter.mp (he h)).1).2, fun _ h => (mem_filter.mp (he h)).2⟩
    apply card_le_card_of_injOn (fun s => insert u s)
    · intro s hs
      obtain ⟨hne,hsub,hr⟩ := info s hs
      obtain ⟨hc,hf⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hu hsub, by rw [card_insert_of_notMem hne, (mem_powersetCard.mp hc).2]⟩, ?_⟩,
        not_not.mpr (mem_insert_self _ _)⟩
      intro x hx y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact h0 x (insert_subset hu hsub hx)
      rcases mem_insert.mp hx with he|hx
      · rw [he]; exact hr _ hy
      · exact hf _ hx _ hy
    · intro s hs t ht he
      simpa [(info s hs).1, (info t ht).1] using congrArg (fun z : Finset (Fin n) => z.erase u) he

theorem initial_step (W : Finset (Fin n)) (u : Fin n) (hu : u ∈ W) (h0 : source r W u)
    (j t : ℕ) :
    (∑ v ∈ W, (t+1-deg r W v).choose (j+1)) ≤
    (t+1).choose (j+1) + (∑ v ∈ W.erase u, (t-deg r (W.erase u) v).choose (j+1)) +
      ∑ v ∈ W.erase u with ¬r u v,
        (t-deg r {x ∈ W.erase u | ¬r u x} v).choose j := by
  have he : deg r W u = 0 := by
    unfold deg
    rw [filter_eq_empty_iff.mpr h0, card_empty]
  rw [← add_sum_erase W _ hu, he, Nat.sub_zero, add_assoc, sum_filter, ← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro v _
  have hd : deg r W v = deg r (W.erase u) v + if r u v then 1 else 0 := by
    unfold deg
    simp only [card_filter]
    rw [← add_sum_erase W _ hu, add_comm]
  rw [hd]
  by_cases hv : r u v
  · simp [hv]
  simp only [hv, not_false_eq_true, ite_true, ite_false, add_zero]
  by_cases h : deg r (W.erase u) v ≤ t
  · have hm : deg r {x ∈ W.erase u | ¬r u x} v ≤ deg r (W.erase u) v :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    rw [show t+1-deg r (W.erase u) v = t-deg r (W.erase u) v + 1 by omega,
      Nat.choose_succ_succ', add_comm]
    exact Nat.add_le_add_left (Nat.choose_le_choose _ (by omega)) _
  · rw [Nat.choose_eq_zero_of_lt (show t+1-deg r (W.erase u) v < j+1 by omega)]
    omega

theorem initial (ha : Acyclic r) (t j : ℕ) (W H : Finset (Fin n))
    (hh : H = W ∨ (0 < j ∧ H ⊆ W ∧ t < #H + j ∧ ∀ u ∈ H, source r W u)) :
    (∑ v ∈ W, (t-deg r W v).choose j) + #(free r (j+1) (W \ H)) ≤
    j * (t+1).choose (j+1) + #(free r (j+1) W) := by
  induction t using Nat.strong_induction_on generalizing j W H with
  | ind t ih =>
    have mono : #(free r (j+1) (W \ H)) ≤ #(free r (j+1) W) := by
      apply card_le_card
      intro s hs
      obtain ⟨hc,hr⟩ := mem_filter.mp hs
      obtain ⟨hsub,he⟩ := mem_powersetCard.mp hc
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans sdiff_subset, he⟩, hr⟩
    by_cases hj : t < j
    · rw [sum_eq_zero (fun v _ => Nat.choose_eq_zero_of_lt (show t-deg r W v < j by omega))]
      omega
    rcases j with _|j
    · have eq : H = W := hh.resolve_right (by simp)
      have hx : free r 1 W = powersetCard 1 W := by
        apply filter_true_of_mem
        intro s hs
        obtain ⟨v,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
        obtain ⟨x,hx,he⟩ := ha {v} (singleton_nonempty _)
        simp only [mem_singleton] at hx
        subst x
        simpa using he v (mem_singleton_self _)
      simp only [eq, sdiff_self, Nat.zero_add, hx, card_powersetCard, Nat.choose_one_right]
      simp [free]
    rcases t with _|t
    · omega
    by_cases hw : W.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hw]; simp
    obtain ⟨u,hu,huH,h0⟩ : ∃ u ∈ W, u ∈ H ∧ source r W u := by
      rcases hh with rfl|⟨_,hs,ht,hsrc⟩
      · obtain ⟨u,hu,he⟩ := ha _ hw
        exact ⟨u,hu,hu,he⟩
      · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #H by omega)
        exact ⟨u,hs hu,hu,hsrc u hu⟩
    have hW := ih t (by omega) (j+1) (W.erase u) (H.erase u) (by
      rcases hh with he|⟨_,hs,ht,hsrc⟩
      · exact .inl (by rw [he])
      exact .inr ⟨by omega, erase_subset_erase _ hs,
        by rw [card_erase_of_mem huH]; omega, fun z hz v hv =>
        hsrc z (mem_of_mem_erase hz) v (mem_of_mem_erase hv)⟩)
    have he : W.erase u \ H.erase u = W \ H := by
      ext x; simp; grind
    rw [he] at hW
    have hZ := ih t (by omega) j {x ∈ W.erase u | ¬ r u x} _ (.inl rfl)
    have hF := free_step r W u hu h0 (j+1)
    have hS := initial_step r W u hu h0 j t
    rw [Nat.choose_succ_succ' (t+1) (j+1)]
    linarith
end Myers.Three
