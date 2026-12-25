module

public import Shen.Long.Halving.Cuts

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset
variable {E : Type*} [Fintype E] (p : Equiv.Perm E)

/-- Number successive occurrences greedily. Only the newest occurrence
can still need a successor outside the numbered set. -/
private theorem partial_ordering (n : ℕ) (hn : n ≤ Fintype.card E) :
    ∃ (s : Finset E) (r : E → ℕ), s.card = n ∧ Set.InjOn r s ∧
      (∀ a ∈ s, r a < n) ∧ ∀ a ∈ s, r a + 1 < n → p a ∈ s ∧ r (p a) ≤ r a + 1 := by
  classical
  induction n with
  | zero => exact ⟨∅, fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨s,r,hc,hi,hb,hs⟩ := ih (by omega)
    have next : ∃ b ∉ s, ∀ a ∈ s, p a ∉ s → p a = b := by
      by_cases h : ∃ a ∈ s, p a ∉ s
      · obtain ⟨a,ha,hpa⟩ := h
        refine ⟨p a,hpa,fun x hx hpx => congrArg p (hi hx ha ?_)⟩
        have h₁ := hb a ha
        have h₂ := hb x hx
        have h₃ : ¬ r a + 1 < n := fun h => hpa (hs a ha h).1
        have h₄ : ¬ r x + 1 < n := fun h => hpx (hs x hx h).1
        omega
      · obtain ⟨b,_,hb'⟩ := exists_mem_notMem_of_card_lt_card
          (show s.card < (univ : Finset E).card by rw [hc,card_univ]; omega)
        exact ⟨b,hb',fun a ha hpa => False.elim (h ⟨a,ha,hpa⟩)⟩
    obtain ⟨b,hb',hp⟩ := next
    let R := fun a => if a = b then n else r a
    have old (a) (ha : a ∈ s) : R a = r a :=
      ite_eq_right (fun h : a = b => hb' (h ▸ ha))
    have new : R b = n := by simp [R]
    refine ⟨insert b s, R, by rw [card_insert_of_notMem hb',hc], ?_, ?_, ?_⟩
    · intro x hx0 y hy0 he
      rcases mem_insert.mp hx0 with rfl | hx <;> rcases mem_insert.mp hy0 with rfl | hy
      · rfl
      · rw [new,old y hy] at he
        exact False.elim ((hb y hy).ne he.symm)
      · rw [old x hx,new] at he
        exact False.elim ((hb x hx).ne he)
      · rw [old x hx,old y hy] at he
        exact hi hx hy he
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · rw [new]; omega
      rw [old a ha]
      exact (hb a ha).trans (Nat.lt_succ_self _)
    · intro a ha h
      rcases mem_insert.mp ha with rfl | ha
      · rw [new] at h; omega
      rw [old a ha] at h ⊢
      by_cases lt : r a + 1 < n
      · obtain ⟨hm,hle⟩ := hs a ha lt
        exact ⟨mem_insert_of_mem hm, by rw [old _ hm]; exact hle⟩
      by_cases hm : p a ∈ s
      · exact ⟨mem_insert_of_mem hm, by rw [old _ hm]; have := hb _ hm; omega⟩
      rw [hp a ha hm, new]
      exact ⟨mem_insert_self _ _, by omega⟩

theorem order_perm :
    ∃ r : E ≃ Fin (Fintype.card E), ∀ a, (r (p a)).val ≤ (r a).val + 1 := by
  obtain ⟨s,r,hc,hi,hb,hs⟩ := partial_ordering p _ le_rfl
  have he := (card_eq_iff_eq_univ s).mp hc
  subst s
  let f := fun a => (⟨r a,hb a (mem_univ _)⟩ : Fin (Fintype.card E))
  have inj : Function.Injective f := fun a b h =>
    hi (mem_univ a) (mem_univ b) (congrArg Fin.val h)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp⟩), fun a => ?_⟩
  change r (p a) ≤ r a + 1
  by_cases h : r a + 1 < Fintype.card E
  · exact (hs a (mem_univ _) h).2
  have := hb (p a) (mem_univ _)
  omega

/-- Every backwards step closes a prefix. Because a forward step advances
at most one position, only the first vertex outside the prefix could be
reached. Its predecessor is already outside. -/
theorem enumerate :
    ∃ (r : E ≃ Fin (Fintype.card E)) (L : Trails (Fintype.card E)),
      (∀ a ∈ L.starts, a ≤ L.last a) ∧
      ∀ e, (r (p e)).val = (r e).val + 1 ∨
        (r (p e) ∈ L.starts ∧ L.last (r (p e)) = r e) := by
  obtain ⟨r,hr⟩ := order_perm p
  let last := fun b => r (p.symm (r.symm b))
  have inv (e) : last (r (p e)) = r e := by simp [last]
  let starts := univ.filter fun b => b ≤ last b
  have sep : ∀ a ∈ starts, ∀ b ∈ starts, a < b → last a < b := by
    intro a _ b hb hab
    have hb' : b ≤ last b := (mem_filter.mp hb).2
    classical
    let S := univ.filter fun e => r e < b
    have sub : S.image p ⊆ S := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      have h : r e < b := (mem_filter.mp he).2
      have ne : r (p e) ≠ b := by
        intro h0
        rw [← h0,inv] at hb'
        exact h.not_ge (h0 ▸ hb')
      have := hr e
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have eq := eq_of_subset_of_card_le sub (card_image_of_injective S p.injective).ge
    have ha : r.symm a ∈ S := mem_filter.mpr ⟨mem_univ _, by simpa using hab⟩
    rw [← eq] at ha
    obtain ⟨e,he,heq⟩ := mem_image.mp ha
    unfold last
    rw [← heq,p.symm_apply_apply]
    exact (mem_filter.mp he).2
  refine ⟨r, ⟨starts,last,sep⟩, fun _ h => (mem_filter.mp h).2, fun e => ?_⟩
  have := hr e
  by_cases h : (r (p e)).val = (r e).val + 1
  · exact Or.inl h
  exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _, by rw [inv]; omega⟩,inv e⟩

end BrualdiShen.Long.Halving
