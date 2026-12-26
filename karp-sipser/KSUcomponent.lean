module
public import KSU
@[expose] public section

/-! An edge lower bound from a lower bound on all component sizes.
A maximal connected-size candidate has no crossing edge. Remove the
candidate and iterate, charging one missing edge per component. -/
namespace U
open Finset

variable {V : Type} [DecidableEq V]

private def ints (Q : Finset (V × V)) (T : Finset V) :=
  Q.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)

theorem component_aux (Q : Finset (V × V)) (T : Finset V) (L : ℕ)
    (inside : ∀ e ∈ Q, e.1 ∈ T ∧ e.2 ∈ T)
    (far : ∀ X : Finset V, X ⊆ T → X.Nonempty →
      (∀ e ∈ Q, e.1 ∈ X ↔ e.2 ∈ X) → L ≤ X.card) :
    T.card * L ≤ Q.card * L + T.card := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp empty
  let F := T.powerset.filter (fun X => X.card ≤ (ints Q X).card + 1)
  have ha' : ({a} : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simp⟩
  obtain ⟨X,hx,mx⟩ := exists_max_image F Finset.card ⟨_,ha'⟩
  obtain ⟨sub,b⟩ := mem_filter.mp hx
  have xt := mem_powerset.mp sub
  have pos : X.Nonempty := card_pos.mp (by simpa using mx _ ha')
  have extend (v : V) (hv : v ∈ T) (e : V × V) (he : e ∈ Q)
      (h : e.1 ∈ insert v X ∧ e.2 ∈ insert v X) (incid : e.1 = v ∨ e.2 = v) : v ∈ X := by
    by_contra no
    have ne : e ∉ ints Q X := by
      intro hm
      have f := (mem_filter.mp hm).2
      by_cases e₁ : e.1 = v
      · exact no (e₁ ▸ f.1)
      by_cases e₂ : e.2 = v
      · exact no (e₂ ▸ f.2)
      exact incid.elim e₁ e₂
    have inc : insert e (ints Q X) ⊆ ints Q (insert v X) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_filter.mpr ⟨he,h⟩
      obtain ⟨hd,hd₁,hd₂⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hd,mem_insert_of_mem hd₁,mem_insert_of_mem hd₂⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem ne] at bound
    have add : insert v X ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hv xt),by rw [card_insert_of_notMem no]; omega⟩
    have bad := mx _ add
    rw [card_insert_of_notMem no] at bad
    omega
  have closed (e : V × V) (he : e ∈ Q) : e.1 ∈ X ↔ e.2 ∈ X :=
    ⟨fun h => extend _ (inside _ he).2 e he ⟨mem_insert_of_mem h,mem_insert_self _ _⟩ (.inr rfl),
      fun h => extend _ (inside _ he).1 e he ⟨mem_insert_self _ _,mem_insert_of_mem h⟩ (.inl rfl)⟩
  have size := far X xt pos closed
  let R := T \ X
  have rest (Y : Finset V) (hy : Y ⊆ R) (yn : Y.Nonempty)
      (cl : ∀ e ∈ ints Q R, e.1 ∈ Y ↔ e.2 ∈ Y) : L ≤ Y.card := by
    apply far _ (hy.trans sdiff_subset) yn
    intro e he
    have c := closed _ he
    obtain ⟨i,j⟩ := inside _ he
    by_cases h : e.1 ∈ X
    · have hi : e.1 ∉ Y := fun h' => (mem_sdiff.mp (hy h')).2 h
      have hj : e.2 ∉ Y := fun h' => (mem_sdiff.mp (hy h')).2 (c.mp h)
      simp [hi,hj]
    exact cl _ (mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨i,h⟩,mem_sdiff.mpr ⟨j,mt c.mpr h⟩⟩)
  have eq : R.card + X.card = T.card := card_sdiff_add_card_eq_card xt
  have lt : R.card < T.card := by have := card_pos.mpr pos; omega
  have recb := component_aux (ints Q R) R L (fun _ he => (mem_filter.mp he).2) rest
  have dis : Disjoint (ints Q R) (ints Q X) := by
    apply disjoint_left.mpr
    intro e hr hx
    exact (mem_sdiff.mp (mem_filter.mp hr).2.1).2 (mem_filter.mp hx).2.1
  have count := card_le_card (show ints Q R ∪ ints Q X ⊆ Q from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at count
  have a₁ := Nat.mul_le_mul_right L count
  have a₂ := Nat.mul_le_mul_right L b
  rw [Nat.add_mul] at a₁
  rw [Nat.add_mul,one_mul] at a₂
  rw [← eq,Nat.add_mul]
  omega
termination_by T.card

open scoped Classical in
theorem component_bound (E : V → V → Prop) (S A : Finset V) (d : Disjoint S A) (L : ℕ)
    (far : ∀ X : Finset V, X ⊆ S ∪ A → X.Nonempty →
      (∀ i ∈ S, ∀ j ∈ A, E i j → (i ∈ X ↔ j ∈ X)) → L ≤ X.card) :
    (S.card + A.card)*L ≤ (((S ×ˢ A).filter (fun e => E e.1 e.2)).card)*L + (S.card + A.card) := by
  rw [← card_union_of_disjoint d]
  apply component_aux
  · intro e he
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp he).1
    exact ⟨mem_union_left _ i,mem_union_right _ j⟩
  intro X hX hn cl
  exact far X hX hn fun i hi j hj e => cl (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,e⟩)

end U
