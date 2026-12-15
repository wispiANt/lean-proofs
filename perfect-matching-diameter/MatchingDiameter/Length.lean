module

public import MatchingDiameter.Uniform

@[expose] public section
open Equiv Equiv.Perm Finset
namespace MatchingDiameter
variable {α : Type} [DecidableEq α] [Fintype α]

def len (p : Perm α) := p.support.card - p.cycleType.card

lemma cycle_card_le (p : Perm α) : p.cycleType.card ≤ p.support.card := by
  induction p using cycle_induction_on with
  | base_one => simp
  | base_cycles s h => rw [h.cycleType]; simpa using (show 1 ≤ s.support.card from
      le_trans (by decide : 1 ≤ 2) h.two_le_card_support)
  | induction_disjoint s t d _ a b =>
    rw [d.card_support_mul,d.cycleType_mul,Multiset.card_add]
    exact Nat.add_le_add a b

lemma len_partition (p : Perm α) : len p + p.partition.parts.card = Fintype.card α := by
  rw [len,parts_partition,Multiset.card_add,Multiset.card_replicate]
  have := cycle_card_le p
  have := p.support.card_le_univ
  omega

lemma len_mul {s t : Perm α} (d : s.Disjoint t) : len (s*t) = len s + len t := by
  unfold len
  rw [d.card_support_mul,d.cycleType_mul,Multiset.card_add]
  have := cycle_card_le s
  have := cycle_card_le t
  omega

abbrev Swaps (w : List (Perm α)) := ∀ a ∈ w, a.IsSwap

lemma cycle_word (s : Perm α) (h : IsCycle s) :
    ∃ w, Swaps w ∧ w.prod = s ∧ w.length ≤ len s := by
  have hc := h
  obtain ⟨x,hx,_⟩ := h
  rw [len,hc.cycleType,Multiset.card_singleton]
  by_cases he : s (s x) = x
  · refine ⟨[s],by simpa [Swaps] using (show IsSwap s from
      ⟨x,s x,Ne.symm hx,hc.eq_swap_of_apply_apply_eq_self hx he⟩),by simp,?_⟩
    have := hc.two_le_card_support
    simp; omega
  have ht := hc.swap_mul hx he
  obtain ⟨w,hw,hp,hl⟩ := cycle_word _ ht
  refine ⟨swap x (s x) :: w,?_,?_,?_⟩
  · exact List.forall_mem_cons.mpr ⟨⟨_,_,Ne.symm hx,rfl⟩,hw⟩
  · simp [hp,← mul_assoc]
  · rw [len,ht.cycleType,Multiset.card_singleton] at hl
    rw [List.length_cons]
    have := ht.two_le_card_support
    have := card_support_swap_mul hx
    omega
termination_by s.support.card
decreasing_by exact card_support_swap_mul hx

theorem word (s : Perm α) : ∃ w, Swaps w ∧ w.prod = s ∧ w.length ≤ len s := by
  induction s using cycle_induction_on with
  | base_one => exact ⟨[],by simp [Swaps],rfl,by simp⟩
  | base_cycles s h => exact cycle_word _ h
  | induction_disjoint s t d _ a b =>
    obtain ⟨u,hu,rfl,eu⟩ := a
    obtain ⟨v,hv,rfl,ev⟩ := b
    exact ⟨u ++ v,List.forall_mem_append.mpr ⟨hu,hv⟩,List.prod_append,
      by rw [List.length_append,len_mul d]; omega⟩

/-- Every color constant under p is constant along each nontrivial cycle. -/
lemma image_support (s : Perm α) (f : α → α) (h : ∀ x, f (s x) = f x) :
    (s.support.image f).card ≤ s.cycleType.card := by
  induction s using cycle_induction_on with
  | base_one => simp
  | base_cycles s hc =>
    rw [hc.cycleType,Multiset.card_singleton]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨k,rfl⟩ := hc.exists_pow_eq (mem_support.mp hx) (mem_support.mp hy)
    suffices ∀ m : ℕ, f ((s^m) x) = f x from (this k).symm
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Perm.mul_apply,h,ih]
  | induction_disjoint s t d _ a b =>
    rw [d.support_mul,image_union,d.cycleType_mul,Multiset.card_add]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · apply a
      intro x
      rcases d x with e|e
      · rw [e]
      · simpa [e] using h x
    · apply b
      intro x
      rw [d.commute.eq] at h
      rcases d x with e|e
      · simpa [e] using h x
      · rw [e]

lemma word_coloring (w : List (Perm α)) (hw : Swaps w) :
    ∃ f : α → α, (∀ x, f (w.prod x) = f x) ∧
      Fintype.card α ≤ (univ.image f).card + w.length := by
  induction w with
  | nil => exact ⟨id,fun _ => rfl,by simp⟩
  | cons a w ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp hw
    obtain ⟨x,y,hxy,rfl⟩ := ha
    obtain ⟨f,hf,he⟩ := ih ht
    let g := fun z => if f z = f x then f y else f z
    refine ⟨g,?_,?_⟩
    · have hg (z) : g (swap x y z) = g z := by
        by_cases hx : z = x
        · simp [hx,g]
        by_cases hy : z = y
        · simp [hy,g]
        rw [swap_apply_of_ne_of_ne hx hy]
      intro z
      rw [List.prod_cons,Perm.mul_apply,hg]
      simp only [g,hf]
    · have sub : univ.image f ⊆ insert (f x) (univ.image g) := by
        intro z hz
        obtain ⟨z,_,rfl⟩ := mem_image.mp hz
        by_cases h : f z = f x
        · exact mem_insert.mpr (.inl h)
        exact mem_insert.mpr (.inr (mem_image.mpr ⟨z,mem_univ _,by simp [g,h]⟩))
      have := (card_le_card sub).trans (card_insert_le _ _)
      rw [List.length_cons]
      omega

lemma len_le_word (w : List (Perm α)) (hw : Swaps w) : len w.prod ≤ w.length := by
  obtain ⟨f,hf,he⟩ := word_coloring w hw
  have h := image_support _ _ hf
  have h1 := card_union_le (w.prod.support.image f) (w.prod.supportᶜ.image f)
  rw [← image_union,union_compl] at h1
  have h2 := card_image_le (f := f) (s := w.prod.supportᶜ)
  rw [card_compl] at h2
  have := w.prod.support.card_le_univ
  unfold len
  omega

lemma len_triangle (s t : Perm α) : len (s*t) ≤ len s + len t := by
  obtain ⟨u,hu,rfl,eu⟩ := word s
  obtain ⟨v,hv,rfl,ev⟩ := word t
  rw [← List.prod_append]
  exact (len_le_word _ (List.forall_mem_append.mpr ⟨hu,hv⟩)).trans
    (by rw [List.length_append]; omega)
end MatchingDiameter
