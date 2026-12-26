module

public import CrossBiased.Shift

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {u v : Fin n} {A B : Family n} {S T : Point n}

def Down (u v : Fin n) (B : Family n) (S : Point n) :=
  u ∉ S ∧ v ∉ S ∧ insert u S ∉ B ∧ insert v S ∈ B

theorem swap_insert (hu : u ∉ S) (hv : v ∉ S) :
    swapPt u v (insert v S) = insert u S := by
  rw [swapPt, map_insert]
  change insert (Equiv.swap u v v) (swapPt u v S) = _
  rw [Equiv.swap_apply_right, swap_fixed (by simp [hu,hv])]

theorem singletons (hne : u ≠ v) (B : Family n) (hu : u ∉ S) (hv : v ∉ S) :
    (insert u S ∈ shift u v B ↔ insert u S ∈ B ∨ insert v S ∈ B) ∧
    (insert v S ∈ shift u v B ↔ insert v S ∈ B ∧ insert u S ∈ B) := by
  have h : swapPt u v (insert u S) = insert v S := by
    simpa only [swap_insert hu hv] using (swap_swap (i := u) (j := v) (a := insert v S))
  simp [shift_mem, hne, hu, swap_insert hu hv, h]

lemma erase_unique {a : Fin n} {X Y : Point n} (hx : a ∉ X) (hy : a ∉ Y)
    (h : insert a X = insert a Y) : X = Y := by
  simpa [hx,hy] using congrArg (fun Z : Point n => Z.erase a) h

theorem change_shift (hne : u ≠ v) (B : Family n) :
    Change u v (shift u v B) B (Down u v B) := by
  refine ⟨?_,?_,?_⟩
  · intro S hu hv h
    exact (singletons hne B hu hv).1.mpr (.inr ((singletons hne B hu hv).2.mp h).1)
  · rintro S ⟨hu,hv,h₁,h₂⟩
    obtain ⟨a,b⟩ := singletons hne B hu hv
    exact ⟨hu,hv,a.mpr (.inr h₂),fun h => h₁ (b.mp h).2⟩
  · intro x
    constructor
    · intro hx
      by_cases h : x ∈ shift u v B
      · exact .inl ⟨h,by rintro ⟨S,hs,rfl⟩; exact hs.2.2.1 hx⟩
      right
      rw [shift_mem] at h
      split at h
      · exact False.elim (h (.inl hx))
      rename_i hu
      have hn : swapPt u v x ∉ B := fun e => h ⟨hx,e⟩
      have hv : v ∈ x := by
        by_contra hv
        rw [swap_fixed (by simp [hu,hv])] at hn
        contradiction
      rw [swap_down hu hv] at hn
      exact ⟨x.erase v,⟨by simp [hu],by simp,hn,by rwa [insert_erase hv]⟩,(insert_erase hv).symm⟩
    · rintro (⟨h,hn⟩|⟨S,h,rfl⟩)
      · by_contra hx
        obtain ⟨hu,hv,hs⟩ := new_mem h hx
        have e : swapPt u v x = insert v (x.erase u) := by
          have e := swap_insert (u := u) (v := v) (S := x.erase u) (by simp) (by simp [hv])
          rw [insert_erase hu] at e
          exact (congrArg (swapPt u v) e).symm.trans swap_swap
        rw [e] at hs
        exact hn ⟨x.erase u,⟨by simp,by simp [hv],by rwa [insert_erase hu],hs⟩,
          (insert_erase hu).symm⟩
      · exact h.2.2.2

variable {a b : Point n → Prop}

theorem Change.sections (h : Change u v A B a) (hne : u ≠ v) (hu : u ∉ S) (hv : v ∉ S) :
    (insert u S ∈ B ↔ insert u S ∈ A ∧ ¬ a S) ∧
    (insert v S ∈ B ↔ insert v S ∈ A ∨ a S) := by
  have e₁ : (∃ T, a T ∧ insert u S = insert u T) ↔ a S := by
    constructor
    · rintro ⟨T,ht,he⟩
      rwa [erase_unique hu (h.2.1 T ht).1 he]
    · exact fun ha => ⟨_,ha,rfl⟩
  have e₂ : (∃ T, a T ∧ insert v S = insert v T) ↔ a S := by
    constructor
    · rintro ⟨T,ht,he⟩
      rwa [erase_unique hv (h.2.1 T ht).2.1 he]
    · exact fun ha => ⟨_,ha,rfl⟩
  have no₁ : ¬ ∃ T, a T ∧ insert u S = insert v T := by
    rintro ⟨T,_,he⟩
    have : v ∈ insert u S := he.symm ▸ mem_insert_self _ _
    simp [hne.symm,hv] at this
  have no₂ : ¬ ∃ T, a T ∧ insert v S = insert u T := by
    rintro ⟨T,_,he⟩
    have : u ∈ insert v S := he.symm ▸ mem_insert_self _ _
    simp [hne,hu] at this
  rw [h.2.2, h.2.2 (insert v S),e₁,e₂]
  simp only [no₁,no₂,not_false_eq_true,and_true,or_false,and_self]

theorem Change.forward (h : Change u v A B a) (hne : u ≠ v) :
    shift u v B = A := by
  ext x
  by_cases he : u ∈ x ↔ v ∈ x
  · have he' : x ∈ B ↔ x ∈ A := by
      rw [h.2.2]
      constructor
      · rintro (⟨hx,_⟩|⟨S,hs,rfl⟩)
        · exact hx
        · simp [hne,(h.2.1 S hs).1] at he
      · intro hx
        left
        refine ⟨hx,?_⟩
        rintro ⟨S,hs,rfl⟩
        simp [hne.symm,(h.2.1 S hs).2.1] at he
    rw [shift_mem,swap_fixed he,he']
    split <;> tauto
  have aux (S : Point n) (hu : u ∉ S) (hv : v ∉ S) :
      (insert u S ∈ shift u v B ↔ insert u S ∈ A) ∧
      (insert v S ∈ shift u v B ↔ insert v S ∈ A) := by
    obtain ⟨hu',hv'⟩ := h.sections hne hu hv
    obtain ⟨h₁,h₂⟩ := singletons hne B hu hv
    have hs := h.1 S hu hv
    have ha : a S → insert u S ∈ A ∧ insert v S ∉ A := fun hs => (h.2.1 _ hs).2.2
    rw [h₁,h₂,hu',hv']
    by_cases e : a S
    · simp [e,(ha e).1,(ha e).2]
    · simp [e,or_iff_left_of_imp hs,and_iff_left_of_imp hs]
  by_cases hu : u ∈ x
  · have hv : v ∉ x := by tauto
    simpa only [insert_erase hu] using (aux (x.erase u) (by simp) (by simp [hv])).1
  · have hv : v ∈ x := by tauto
    simpa only [insert_erase hv] using (aux (x.erase v) (by simp [hu]) (by simp)).2

theorem opposite_card (hne : u ≠ v) (hv : v ∉ S) (hu : u ∉ T) :
    (insert u S ∩ insert v T).card = (S ∩ T).card := by
  congr 1
  ext i
  by_cases h : i = u
  · subst i; simp [hne,hu]
  by_cases k : i = v
  · subst i; simp [hne.symm,hv]
  simp [h,k]

theorem shift_inverse {A B : Family n} (hc : Cross t (A,B)) (hpos : 0 < t) (huv : u < v) :
    Inverse t (shift u v A,shift u v B) (A,B) := by
  refine ⟨u,v,_,_,huv,change_shift huv.ne A,change_shift huv.ne B,?_⟩
  intro S T hs ht he
  have aux {C : Family n} {X : Point n} (hx : Vertex u v (shift u v C) X)
      (hn : ¬ Down u v C X) : insert u X ∈ C := by
    rcases (singletons huv.ne C hx.1 hx.2.1).1.mp hx.2.2.1 with h|h
    · exact h
    · by_contra h'
      exact hn ⟨hx.1,hx.2.1,h',h⟩
  constructor
  · intro ha
    by_contra hb
    have h := hc _ ha.2.2.2 _ (aux ht hb)
    rw [inter_comm,opposite_card huv.ne ht.2.1 hs.1,inter_comm] at h
    omega
  · intro hb
    by_contra ha
    have h := hc _ (aux hs ha) _ hb.2.2.2
    rw [opposite_card huv.ne hs.2.1 ht.1] at h
    omega

variable {C D : Family n}

theorem one_changed (hne : u ≠ v) (hc : Cross t (A,B))
    (ha : Change u v A C a) (hb : Change u v B D b)
    (agree : ∀ X Y, Vertex u v A X → Vertex u v B Y →
      (X ∩ Y).card = t-1 → (a X ↔ b Y))
    (hs : a S) {y : Point n} (hy : y ∈ B) (hy' : y ∈ D) :
    t ≤ (insert v S ∩ y).card := by
  have va := ha.2.1 S hs
  have h := hc _ va.2.2.1 y hy
  by_cases hu : u ∈ y
  · by_cases hv : v ∈ y
    · have e : swapPt u v y = y := swap_fixed (by simp [hu,hv])
      have e' := swap_inter u v (insert v S) y
      rw [swap_insert va.1 va.2.1,e] at e'; omega
    let X := y.erase u
    have h₁ : u ∉ X := by simp [X]
    have h₂ : v ∉ X := by simp [X,hv]
    have hx : insert u X = y := insert_erase hu
    by_cases hyv : insert v X ∈ B
    · have hh := hc _ va.2.2.1 _ hyv
      rw [opposite_card hne va.2.1 h₁] at hh
      exact hh.trans (card_le_card (inter_subset_inter (subset_insert _ _) (erase_subset _ _)))
    have vb : Vertex u v B X := ⟨h₁,h₂,by rwa [hx],hyv⟩
    have hf : ¬ b X := ((hb.sections hne h₁ h₂).1.mp (hx.symm ▸ hy')).2
    have hn : (S ∩ X).card ≠ t-1 := fun e => hf ((agree _ _ va vb e).mp hs)
    rw [← hx,← insert_inter_distrib,card_insert_of_notMem (by simp [h₁])] at h
    have hl : t ≤ (S ∩ X).card := by omega
    exact hl.trans (card_le_card (inter_subset_inter (subset_insert _ _) (erase_subset _ _)))
  · apply h.trans
    apply card_le_card
    intro i hi
    obtain ⟨hi,hiy⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_insert_of_mem ((mem_insert.mp hi).resolve_left
      (fun e => hu (e ▸ hiy))),hiy⟩

theorem inverse_cross {R U : Rows n} (hc : Cross t R) (hi : Inverse t R U) :
    Cross t U := by
  obtain ⟨A,B⟩ := R
  obtain ⟨C,D⟩ := U
  obtain ⟨u,v,a,b,huv,ha,hb,agree⟩ := hi
  intro x hx y hy
  rcases (ha.2.2 x).mp hx with ⟨hx',_⟩|⟨S,hs,rfl⟩
  · rcases (hb.2.2 y).mp hy with ⟨hy',_⟩|⟨T,ht,rfl⟩
    · exact hc _ hx' _ hy'
    · rw [inter_comm]
      exact one_changed huv.ne hc.symm hb ha
        (fun X Y hX hY he => (agree Y X hY hX (by rwa [inter_comm])).symm) ht hx' hx
  · rcases (hb.2.2 y).mp hy with ⟨hy',_⟩|⟨T,ht,rfl⟩
    · exact one_changed huv.ne hc ha hb agree hs hy' hy
    · have va := ha.2.1 S hs
      have vb := hb.2.1 T ht
      have he := swap_inter u v (insert v S) (insert v T)
      rw [swap_insert va.1 va.2.1,swap_insert vb.1 vb.2.1] at he
      rw [← he]
      exact hc _ va.2.2.1 _ vb.2.2.1

theorem inverse_iff {R U : Rows n} (ht : 0 < t) (hc : Cross t R) :
    Inverse t R U ↔ Cross t U ∧ ∃ u v : Fin n, u < v ∧
      R = (shift u v U.1,shift u v U.2) := by
  constructor
  · intro h
    refine ⟨inverse_cross hc h,?_⟩
    obtain ⟨u,v,_,_,huv,ha,hb,_⟩ := h
    exact ⟨u,v,huv,Prod.ext (ha.forward huv.ne).symm (hb.forward huv.ne).symm⟩
  · rintro ⟨hu,u,v,huv,rfl⟩
    exact shift_inverse hu ht huv

theorem inverse_score {R U : Rows n} (hi : Inverse t R U) (p q : ℝ) :
    score p q R = score p q U := by
  obtain ⟨u,v,_,_,huv,ha,hb,_⟩ := hi
  unfold score
  rw [← ha.forward huv.ne,← hb.forward huv.ne,shift_measure,shift_measure]

theorem inverse_chain {R U : Rows n} {p q : ℝ} (hw : Wins t p q R)
    (hi : Relation.ReflTransGen (Inverse t) R U) : Wins t p q U := by
  induction hi with
  | refl => exact hw
  | tail _ h ih => exact ⟨inverse_cross ih.1 h,by rw [← inverse_score h]; exact ih.2⟩

theorem reach_shifted {p q : ℝ} (ht : 0 < t) (ha : Increasing A) (hb : Increasing B)
    (hw : Wins t p q (A,B)) :
    ∃ R : Rows n, Shifted R.1 ∧ Shifted R.2 ∧ Wins t p q R ∧
      Relation.ReflTransGen (Inverse t) R (A,B) := by
  refine shift_induction (t := t) (fun X Y => Wins t p q (X,Y) →
    ∃ R : Rows n, Shifted R.1 ∧ Shifted R.2 ∧ Wins t p q R ∧
      Relation.ReflTransGen (Inverse t) R (X,Y)) ?_ ?_ ha hb hw.1 hw
  · exact fun X Y _ _ _ hx hy h => ⟨(X,Y),hx,hy,h,.refl⟩
  · intro X Y _ _ hc i j hij ih h
    have hi := shift_inverse hc ht hij
    obtain ⟨R,h₁,h₂,h₃,h₄⟩ := ih ⟨hc.shifted i j,by rw [inverse_score hi]; exact h.2⟩
    exact ⟨R,h₁,h₂,h₃,h₄.tail hi⟩

end CrossBiased
