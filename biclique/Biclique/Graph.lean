module
public import Biclique.Defs
public section
namespace Biclique
open SimpleGraph Finset
-- Adapted from wispiANt's Kiraly.Lower, retaining only the component transfer.
section Transfer
variable {L R C A : Type}

theorem transfer (f : L → R → C) (l : L → C → A) (r : R → C → A)
    (agree : ∀ x y, l x (f x y) = r y (f x y)) {b : ℕ}
    (bound : ∀ S : Finset (A × C), (∀ x, ∃ i, (l x i, i) ∈ S) →
      (∀ y, ∃ i, (r y i, i) ∈ S) → b ≤ S.card) :
    ∀ T : Finset (Component f), Covers f T → b ≤ T.card := by
  classical
  let a (i : C) : L ⊕ R → A := Sum.elim (fun x => l x i) (fun y => r y i)
  have edge (i : C) (u v : L ⊕ R) (h : (mono f i).Adj u v) : a i u = a i v := by
    cases u with
    | inl x =>
      cases v with
      | inl => exact False.elim h
      | inr y => change f x y = i at h; subst i; exact agree x y
    | inr y =>
      cases v with
      | inr => exact False.elim h
      | inl x => change f x y = i at h; subst i; exact (agree x y).symm
  have walk (i : C) (u v : L ⊕ R) (p : (mono f i).Walk u v) : a i u = a i v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (edge i _ _ h).trans ih
  let cell (p : Component f) : A × C :=
    (ConnectedComponent.lift (a p.1) (fun u v w _ => walk p.1 u v w) p.2, p.1)
  intro T hT
  have hit (v : L ⊕ R) : ∃ i, (a i v, i) ∈ T.image cell := by
    obtain ⟨⟨i, d⟩, hp, hv⟩ := hT v
    change (mono f i).connectedComponentMk v = d at hv
    subst d
    exact ⟨i, Finset.mem_image.mpr ⟨_, hp, rfl⟩⟩
  exact (bound (T.image cell) (fun x => hit (.inl x)) (fun y => hit (.inr y))).trans
    Finset.card_image_le

end Transfer
variable {L R C : Type}
theorem endpoint [Fintype C] (f : L → R → C) (x : L) (y : R) :
    ∃ T, Covers f T ∧ T.card ≤ 2 * Fintype.card C - 1 := by
  classical
  let a : C → Component f := fun i => ⟨i, (mono f i).connectedComponentMk (.inl x)⟩
  let b : C → Component f := fun i => ⟨i, (mono f i).connectedComponentMk (.inr y)⟩
  let T := univ.image a ∪ (univ.erase (f x y)).image b
  have ha (i) : a i ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have eq (u : L) (v : R) :
      (mono f (f u v)).connectedComponentMk (.inl u) =
      (mono f (f u v)).connectedComponentMk (.inr v) :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show
      (mono f (f u v)).Adj (.inl u) (.inr v) from rfl)
  have hb (i) : b i ∈ T := by
    by_cases h : i = f x y
    · subst i
      have e : a (f x y) = b (f x y) :=
        congrArg (fun z => (⟨f x y,z⟩ : Component f)) (eq x y)
      rw [← e]
      exact ha _
    exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,mem_univ i⟩))
  refine ⟨T,?_,?_⟩
  · rintro (u|v)
    · exact ⟨b (f u y), hb _, eq u y⟩
    · exact ⟨a (f x v), ha _, (eq x v).symm⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    rw [card_erase_of_mem (mem_univ _), card_univ]
    have hp := Fintype.card_pos_iff.mpr (⟨f x y⟩ : Nonempty C)
    omega

theorem fromWords {k : ℕ} (h : Obstruction k) : Sharp k := by
  classical
  obtain ⟨L,R,C,A,il,ir,ic,ia,nl,nr,l,r,hk,cross,left,right,hard⟩ := h
  let f : L → R → C := fun x y => (cross x y).choose
  have agree (x y) : l x (f x y) = r y (f x y) := (cross x y).choose_spec.1
  have bound := transfer f l r agree hard
  refine ⟨L,R,C,il,ir,ic,nl,nr,f,hk,⟨?_,?_⟩,bound,?_⟩
  · intro x i
    obtain ⟨y,hy⟩ := left x i
    exact ⟨y,(cross x y).unique (agree x y) hy⟩
  · intro y i
    obtain ⟨x,hx⟩ := right y i
    exact ⟨x,(cross x y).unique (agree x y) hx⟩
  · obtain ⟨T,ht,le⟩ := endpoint f (Classical.choice nl) (Classical.choice nr)
    rw [hk] at le
    exact ⟨T,ht,le_antisymm le (bound T ht)⟩

theorem refute {k : ℕ} (hk : 2 ≤ k) (h : Sharp k) : ¬ GyárfásLehel := by
  obtain ⟨L,R,C,il,ir,ic,nl,nr,f,eq,_,bound,_⟩ := h
  intro gl
  obtain ⟨T,ht,le⟩ := gl L R C (eq.symm ▸ hk) f
  have := bound T ht
  omega
end Biclique
