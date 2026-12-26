module

public import CrossBiased.Core

@[expose] public section

open Finset
namespace CrossBiased
variable {n d t : ℕ} {p q : ℝ} {A B : Family n} {S x y : Point n}
    {e : Fin d ↪ Fin n}

theorem omitted_bound (hc : Cross t (A,B)) (ht : 1 ≤ t) (hs : Core S A)
    (hx : x ∈ A) (hy : y ∈ B) : t + (S \ x).card ≤ ((S ∪ x) ∩ y).card := by
  have h := vacancy_bound hc ht hs hx hy
  have e : S \ (x ∪ y) = (S \ x) \ y := by ext; simp [and_assoc]
  rw [e] at h
  have h₁ := card_inter_add_card_sdiff (S \ x) y
  have e' : (S ∪ x) ∩ y = ((S \ x) ∩ y) ∪ (x ∩ y) := by
    rw [← union_inter_distrib_right,sdiff_union_self_eq_union]
  have hd : Disjoint ((S \ x) ∩ y) (x ∩ y) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp (mem_inter.mp ha).1).2 (mem_inter.mp hb).1
  rw [e',card_union_of_disjoint hd]
  omega

def height (t : ℕ) (S : Point n) (e : Fin d ↪ Fin n) (B : Family n)
    (hb : B.Nonempty) (X : Point d) : ℤ :=
  min (S.card : ℤ) (B.inf' hb fun y => (((S ∪ X.map e) ∩ y).card : ℤ) - t)

theorem height_le_iff {hb : B.Nonempty} {X : Point d} {a : ℤ} :
    a ≤ height t S e B hb X ↔ a ≤ S.card ∧
      ∀ y ∈ B, a ≤ (((S ∪ X.map e) ∩ y).card : ℤ) - t := by
  simp [height,le_inf'_iff]

theorem height_edges (t : ℕ) (S : Point n) (e : Fin d ↪ Fin n) (hb : B.Nonempty) :
    Edges (height t S e B hb) := by
  intro X i _
  have aux (Y : Point d) := (height_le_iff (t := t) (S := S) (e := e)
    (hb := hb) (X := Y)).mp le_rfl
  constructor
  · apply height_le_iff.mpr
    refine ⟨(aux X).1,fun y hy => (aux X).2 y hy |>.trans ?_⟩
    have hle := card_le_card (s := (S ∪ X.map e) ∩ y)
      (inter_subset_inter (union_subset_union Subset.rfl
        (map_subset_map.mpr (subset_insert i X))) (Subset.refl y))
    omega
  · rw [← sub_le_iff_le_add]
    apply height_le_iff.mpr
    refine ⟨by have := (aux (insert i X)).1; omega,?_⟩
    intro y hy
    have h := (aux (insert i X)).2 y hy
    have hsub : (S ∪ (insert i X).map e) ∩ y ⊆ insert (e i) ((S ∪ X.map e) ∩ y) := by
      intro a ha
      simp only [map_insert,mem_inter,mem_union,mem_insert] at ha ⊢
      tauto
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega

theorem height_shift (hb : B.Nonempty) (hB : Shifted B)
    (ho : StrictMono e) (he : ∀ i, e i ∉ S)
    (X : Point d) (u v : Fin d) (huv : u < v) (hu : u ∉ X) (hv : v ∈ X) :
    height t S e B hb X ≤ height t S e B hb (insert u (X.erase v)) := by
  obtain ⟨h₁,h₂⟩ := (height_le_iff (t := t) (S := S) (e := e)
    (hb := hb) (X := X)).mp le_rfl
  refine height_le_iff.mpr ⟨h₁,?_⟩
  intro y hy
  have hne := (ho huv).ne
  have heq : S ∪ (insert u (X.erase v)).map e = swapPt (e u) (e v) (S ∪ X.map e) := by
    rw [swap_down (by simp [he,hu]) (by simp [hv])]
    rw [map_insert,map_erase]
    ext a
    by_cases h : a = e v
    · subst a; simp [he,hne.symm]
    simp [h,or_left_comm]
  rw [heq]
  by_cases h : e u ∉ y ∧ e v ∈ y
  · have hm := hB _ hy _ _ (ho huv) h.1 h.2
    rw [← swap_down h.1 h.2] at hm
    have hh := swap_inter (e u) (e v) (S ∪ X.map e) (swapPt (e u) (e v) y)
    rw [swap_swap] at hh
    rw [hh]
    exact h₂ _ hm
  by_cases hvy : e v ∈ y
  · have huy : e u ∈ y := by by_contra hh; exact h ⟨hh,hvy⟩
    have hh := swap_inter (e u) (e v) (S ∪ X.map e) y
    rw [swap_fixed (a := y) (by simp [huy,hvy])] at hh
    rw [hh]
    exact h₂ _ hy
  have hs : (S ∪ X.map e) ∩ y ⊆ swapPt (e u) (e v) (S ∪ X.map e) ∩ y := by
    intro a ha
    obtain ⟨ha,hya⟩ := mem_inter.mp ha
    refine mem_inter.mpr ⟨?_,hya⟩
    by_cases h₃ : a = e u
    · subst a; simp [hv]
    by_cases h₄ : a = e v
    · subst a
      contradiction
    rwa [mem_swap,Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  have := card_le_card hs
  have := h₂ _ hy
  omega

theorem trim_active {U : Point n} (hs : active (A,B) ⊆ U) (hx : x ∈ A) : x ∩ U ∈ A := by
  suffices ∀ k : ℕ, ∀ z ∈ A, (z \ U).card = k → z ∩ U ∈ A from this _ x hx rfl
  intro k
  induction k with
  | zero =>
    intro z hz h
    rwa [inter_eq_left.mpr (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h))]
  | succ k ih =>
    intro z hz h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (z \ U).card by omega)
    obtain ⟨hiz,hiU⟩ := mem_sdiff.mp hi
    have h₁ : z.erase i ∈ A := by
      by_contra he
      exact hiU (hs (mem_filter.mpr ⟨mem_univ _,z.erase i,fun e =>
        he (e.1.mpr (by rwa [insert_erase hiz]))⟩))
    have e : z.erase i \ U = (z \ U).erase i := by ext; simp [and_assoc]
    have h₂ := ih _ h₁ (by rw [e,card_erase_of_mem hi,h]; omega)
    rwa [erase_inter,erase_eq_of_notMem (by simp [hiU])] at h₂

theorem height_representation (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hs : Core S A) (hb : B.Nonempty) (he : ∀ i, e i ∉ S)
    (hsup : active (A,B) ⊆ S ∪ univ.map e) :
    (A,B) = layout t S e (height t S e B hb) := by
  let f := height t S e B hb
  let R := layout t S e f
  have hc : Cross t R := layout_cross _ _ _ he _ (height_edges _ _ _ hb)
  have h₁ : A ⊆ R.1 := by
    intro x hx
    have h := trim_active hsup hx
    have hle : (S.card : ℤ) - (x ∩ S).card ≤ f (traceOn e x) := by
      apply height_le_iff.mpr
      refine ⟨by omega,?_⟩
      intro y hy
      have hu := omitted_bound hw.1 hd.1 hs h hy
      have e₁ : S \ (x ∩ (S ∪ univ.map e)) = S \ x := by
        ext i
        simp only [mem_sdiff,mem_inter,mem_union]
        tauto
      have e₂ : S ∪ (x ∩ (S ∪ univ.map e)) = S ∪ (traceOn e x).map e := by
        ext i
        simp only [mem_union,mem_inter,mem_map,mem_univ,true_and,traceOn,mem_filter]
        constructor
        · rintro (hS|⟨hi,hS|⟨j,rfl⟩⟩)
          · exact .inl hS
          · exact .inl hS
          · exact .inr ⟨j,hi,rfl⟩
        · rintro (hS|⟨j,hj,rfl⟩)
          · exact .inl hS
          · exact .inr ⟨hj,.inr ⟨j,rfl⟩⟩
      rw [e₁,e₂,card_sdiff] at hu
      omega
    change x ∈ (layout t S e f).1
    simp only [layout,mem_filter,mem_univ,true_and]
    omega
  have h₂ : B ⊆ R.2 := by
    intro y hy
    have h := ((height_le_iff (S := S) (t := t) (e := e) (hb := hb)
      (X := (traceOn e y)ᶜ)).mp le_rfl).2 y hy
    have hsub : (S ∪ (traceOn e y)ᶜ.map e) ∩ y ⊆ y ∩ S := by
      intro i hi
      obtain ⟨hi,hiy⟩ := mem_inter.mp hi
      refine mem_inter.mpr ⟨hiy,?_⟩
      rcases mem_union.mp hi with hi|hi
      · exact hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hiy⟩)).elim
    have := card_le_card hsub
    simp only [R,layout,mem_filter,mem_univ,true_and,f]
    omega
  exact Prod.ext (Subset.antisymm h₁ (fun _ hx => maximal_left hd hw _ fun _ hy =>
    hc _ hx _ (h₂ hy))) (Subset.antisymm h₂ (fun _ hy =>
      maximal_left hd.symm (wins_symm hw) _ fun _ hx => hc.symm _ hy _ (h₁ hx)))
end CrossBiased
