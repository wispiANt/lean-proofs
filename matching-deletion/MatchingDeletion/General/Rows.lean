module

public import MatchingDeletion.General.Holes

@[expose] public section
namespace MatchingDeletion.General
open Finset
variable {r n C m : ℕ} (L : Layout r n C)

/-- A row contains either no positive positions or two carrying the same label. -/
def Good (f : Fin r → Fin n) : Prop :=
  (∀ i, #{p ∈ L.P i | f p = i} = 0 ∨ #{p ∈ L.P i | f p = i} = 2) ∧
    ∀ p q, p ∈ L.P (f p) → q ∈ L.P (f q) → f p = f q

/-- Fill the rows outside the prescribed pairs with distinct available zeros. -/
lemma fill (S Z : Finset (Fin n)) (dis : Disjoint S Z) (le : m ≤ #S + #Z)
    (a : Fin n → Fin m) (inj : Set.InjOn a S) :
    ∃ F : Fin m → Fin n, Function.Injective F ∧
      ∀ j, (F j ∈ S ∧ a (F j) = j) ∨ (F j ∈ Z ∧ j ∉ S.image a) := by
  classical
  let R := (S.image a)ᶜ
  have size : #R ≤ #Z := by
    have h := card_compl_add_card (S.image a)
    rw [card_image_of_injOn inj,Fintype.card_fin] at h
    unfold R
    omega
  let e : R ↪ Z := (Function.Embedding.nonempty_of_card_le (by simpa using size)).some
  have ex (j : Fin m) : ∃ i, (i ∈ S ∧ a i = j) ∨ ∃ h : j ∈ R, (e ⟨j,h⟩).val = i := by
    by_cases hj : j ∈ S.image a
    · obtain ⟨i,hi,eq⟩ := mem_image.mp hj
      exact ⟨i,.inl ⟨hi,eq⟩⟩
    · exact ⟨_,.inr ⟨mem_compl.mpr hj,rfl⟩⟩
  choose F hF using ex
  have spec (j) : (F j ∈ S ∧ a (F j) = j) ∨ (F j ∈ Z ∧ j ∉ S.image a) := by
    rcases hF j with h|⟨hj,he⟩
    · exact .inl h
    · exact .inr ⟨he ▸ (e ⟨j,hj⟩).prop, mem_compl.mp hj⟩
  refine ⟨F,fun j k h ↦ ?_,spec⟩
  rcases hF j with ⟨sj,aj⟩|⟨hj,ej⟩ <;> rcases hF k with ⟨sk,ak⟩|⟨hk,ek⟩
  · exact aj.symm.trans ((congrArg a h).trans ak)
  · exact (disjoint_left.mp dis sj ((ek.trans h.symm) ▸ (e ⟨k,hk⟩).prop)).elim
  · exact (disjoint_left.mp dis sk ((ej.trans h) ▸ (e ⟨j,hj⟩).prop)).elim
  · exact congrArg Subtype.val (e.injective (Subtype.ext (ej.trans (h.trans ek.symm))))

theorem rows (D : Fin r → Finset (Fin n)) (h : ℕ)
    (hc : C ≤ h) (hd : ∑ p, #(D p) ≤ h)
    (ht : ∑ p, #(D p) + (r * (C - 1) + 1) ≤ r * h)
    (hm : r * (C - 1) + 1 ≤ m) (hn : m + h ≤ n) :
    ∃ F : Fin m → Fin r → Fin n, (∀ j, Good L (F j)) ∧ (∀ j p, F j p ∉ D p) ∧
      ∀ p, Function.Injective fun j ↦ F j p := by
  classical
  obtain ⟨T,size,sub,avoid,cap⟩ := reserve L D h hc hd ht
  let I : Finset (Fin n) := {i | (L.P i).Nonempty}
  have hi : #I ≤ m := L.total.le.trans hm
  let e : I ↪ Fin m := (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  let a (i) := if u : i ∈ I then e ⟨i,u⟩ else (⟨0,by omega⟩ : Fin m)
  have ai : Set.InjOn a I := by
    intro i u j v eq
    simp only [a,mem_coe.mp u,mem_coe.mp v,dite_eq_left] at eq
    exact congrArg Subtype.val (e.injective eq)
  let S (p : Fin r) : Finset (Fin n) := {i | p ∈ T i}
  let Z (p : Fin r) : Finset (Fin n) := {i | p ∉ L.P i ∧ i ∉ D p}
  have si (p) : S p ⊆ I := fun i u ↦ mem_filter.mpr
    ⟨mem_univ _,⟨p,sub i (mem_filter.mp u).2⟩⟩
  have ds (p) : Disjoint (S p) (Z p) := disjoint_left.mpr fun i u v ↦
    (mem_filter.mp v).2.1 (sub i (mem_filter.mp u).2)
  have le (p) : m ≤ #(S p) + #(Z p) := by
    have ce : (S p ∪ Z p)ᶜ = {i ∈ (univ : Finset (Fin n)) | i ∈ D p ∨ (p ∈ L.P i ∧ p ∉ T i)} := by
      ext i
      have := avoid i p
      simp only [mem_compl,mem_union,S,Z,mem_filter,mem_univ,true_and]
      grind
    have eq := card_compl_add_card (S p ∪ Z p)
    rw [ce,card_union_of_disjoint (ds p),Fintype.card_fin] at eq
    have := cap p
    omega
  choose G inj spec using fun p ↦ fill (S p) (Z p) (ds p) (le p) a (ai.mono (si p))
  have pos (p j) (hp : p ∈ L.P (G p j)) : G p j ∈ S p ∧ a (G p j) = j :=
    (spec p j).resolve_right fun z ↦ (mem_filter.mp z.1).2.1 hp
  refine ⟨fun j p ↦ G p j, fun j ↦ ⟨fun i ↦ ?_, fun p q hp hq ↦ ?_⟩, fun j p ↦ ?_, inj⟩
  · have eq : {p ∈ L.P i | G p j = i} = if a i = j then T i else ∅ := by
      ext p
      constructor
      · intro u
        obtain ⟨hp,eq⟩ := mem_filter.mp u
        subst i
        obtain ⟨hs,aj⟩ := pos p j hp
        simpa [aj] using (mem_filter.mp hs).2
      · split
        · rename_i aj
          intro u
          have is : i ∈ S p := mem_filter.mpr ⟨mem_univ _,u⟩
          have gj := (spec p j).resolve_right (fun z ↦ z.2 (mem_image.mpr ⟨i,is,aj⟩))
          exact mem_filter.mpr ⟨sub i u,ai (si p gj.1) (si p is) (gj.2.trans aj.symm)⟩
        · simp
    rw [eq]
    split
    · exact size i
    · simp
  · obtain ⟨sp,ap⟩ := pos p j hp
    obtain ⟨sq,aq⟩ := pos q j hq
    exact ai (si p sp) (si q sq) (ap.trans aq.symm)
  · rcases spec p j with ⟨s,-⟩|z
    · exact avoid _ _ (mem_filter.mp s).2
    · exact (mem_filter.mp z.1).2.2

/-- Each positive label leaves at least one unused vertex. Two distinct
rows with this label would need four distinct copies. -/
theorem rows_le (_hr : 3 ≤ r) (hc : 1 ≤ C) (F : Fin m → Fin r → Fin n)
    (good : ∀ j, Good L (F j)) (inj : ∀ p, Function.Injective fun j ↦ F j p) :
    m + C ≤ n := by
  classical
  let D (p : Fin r) := (univ.image fun j ↦ F j p)ᶜ
  have unused (i) (hi : (L.P i).Nonempty) : ∃ p, i ∈ D p := by
    by_contra! h
    simp [D] at h
    have three := (L.size i).resolve_left (ne_of_gt (card_pos.mpr hi))
    let A (j : Fin m) := {p ∈ L.P i | F j p = i}
    have two (j) (u : (A j).Nonempty) : #(A j) = 2 :=
      ((good j).1 i).resolve_left (ne_of_gt (card_pos.mpr u))
    obtain ⟨p,hp⟩ := hi
    obtain ⟨j,hj⟩ := h p
    have tj := two j ⟨p,mem_filter.mpr ⟨hp,hj⟩⟩
    have ns : ¬ L.P i ⊆ A j := fun s ↦ by have := card_le_card s; omega
    obtain ⟨q,hq,nq⟩ := not_subset.mp ns
    obtain ⟨k,hk⟩ := h q
    have tk := two k ⟨q,mem_filter.mpr ⟨hq,hk⟩⟩
    have ds : Disjoint (A j) (A k) := by
      apply disjoint_left.mpr
      intro x xj xk
      have eq := inj x ((mem_filter.mp xj).2.trans (mem_filter.mp xk).2.symm)
      subst k
      exact nq (mem_filter.mpr ⟨hq,hk⟩)
    have le := card_le_card (show A j ∪ A k ⊆ L.P i from
      union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint ds] at le
    omega
  have count : r * (C - 1) + 1 ≤ ∑ p, #(D p) := by
    rw [← L.total,transpose,card_filter]
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      obtain ⟨p,hp⟩ := unused i hi
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    · exact Nat.zero_le _
  have eq (p) : #(D p) + m = n := by
    simpa [card_image_of_injective _ (inj p), D] using
      card_compl_add_card (univ.image fun j ↦ F j p)
  have tot := sum_congr (s₁ := univ) rfl (fun p _ ↦ eq p)
  rw [sum_add_distrib] at tot
  simp at tot
  by_contra! bad
  have le := Nat.mul_le_mul_left r (show n ≤ m + (C-1) by omega)
  rw [Nat.mul_add] at le
  omega

end MatchingDeletion.General
