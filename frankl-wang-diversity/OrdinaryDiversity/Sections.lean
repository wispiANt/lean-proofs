module

public import OrdinaryDiversity.Ratio
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset
namespace FranklWang
variable {n t : ℕ} {F : Family n} {T R : Finset (Fin n)} {i : Fin n}

def traceFam (F : Family n) (T R : Finset (Fin n)) :=
  F.filter fun A => A ∩ T = R
def deficit (F : Family n) (t : ℕ) (T : Finset (Fin n)) (i : Fin n) :=
  #(fiber t T (T.erase i) Tᶜ \ F)

@[simp] theorem mem_traceFam {A : Finset (Fin n)} :
    A ∈ traceFam F T R ↔ A ∈ F ∧ A ∩ T = R := mem_filter

theorem deficit_add (hu : uniform F t) (ht : #T = 3) (hi : i ∈ T) (hk : 2 ≤ t) :
    deficit F t T i + #(traceFam F T (T.erase i)) = bound n t := by
  have eq : traceFam F T (T.erase i) = fiber t T (T.erase i) Tᶜ ∩ F := by
    ext A
    simp only [mem_traceFam,mem_inter,mem_fiber]
    exact ⟨fun ⟨h,e⟩ => ⟨⟨hu A h,e,fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2⟩,h⟩,
      fun ⟨⟨_,he,_⟩,h⟩ => ⟨h,he⟩⟩
  unfold deficit
  rw [eq,add_comm,card_inter_add_card_sdiff,main_card hk ht hi]

/-- Complements on the ground outside T map opposite traces to a family
whose entire lower shadow consists of holes in the exact-two fiber. -/
theorem opposite_shadow (hu : uniform F t) (hf : intersecting F) (ht : #T = 3)
    (hi : i ∈ T) (hr : R ⊆ {i}) (hk : 4 ≤ t) (hn : 2*t < n)
    : ∃ C : Family n, uniform C (n-3-(t-#R)) ∧ #C = #(traceFam F T R) ∧
      #(shadow^[n-3-(t-#R)-(t-2)] C) ≤ deficit F t T i := by
  let U := Tᶜ
  let r := n-3-(t-#R)
  let l := t-2
  let C := (traceFam F T R).image (fun A => U \ A)
  have hR : #R ≤ 1 := by simpa using card_le_card hr
  have hc : #U = n-3 := by simp [U,card_compl,ht]
  have size : uniform C r := by
    intro X h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hm,he⟩ := mem_traceFam.mp ha
    have eq : U \ A = U \ (A \ T) := by ext; simp [U]; tauto
    have ha := card_inter_add_card_sdiff A T
    rw [he,hu A hm] at ha
    rw [eq,card_sdiff_of_subset (show A \ T ⊆ U from
      fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2),hc]
    unfold r
    omega
  have card : #C = #(traceFam F T R) := by
    apply card_image_of_injOn
    intro A h B g e
    change U \ A = U \ B at e
    have f := (mem_traceFam.mp h).2.trans (mem_traceFam.mp g).2.symm
    ext x
    have := Finset.ext_iff.mp f x
    have := Finset.ext_iff.mp e x
    simp [U] at *
    tauto
  have hs : #(shadow^[r-l] C) ≤ deficit F t T i := by
    apply card_le_card_of_injOn (fun X => X ∪ T.erase i)
    · intro X hx
      obtain ⟨Y,hy,hxy,heq⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hx
      have hy' := size Y hy
      have hx' : #X = t-2 := by unfold r l at *; omega
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,htr⟩ := mem_traceFam.mp ha
      have hd : Disjoint X T :=
        disjoint_left.mpr fun _ h => mem_compl.mp (mem_sdiff.mp (hxy h)).1
      apply mem_sdiff.mpr
      constructor
      · apply mem_fiber.mpr
        refine ⟨?_,?_,?_⟩
        · rw [card_union_of_disjoint (hd.mono_right (erase_subset _ _)),
            card_erase_of_mem hi,hx',ht]
          omega
        · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,
            inter_eq_left.mpr (erase_subset _ _)]
        · intro x h
          exact mem_compl.mpr (mem_sdiff.mp h).2
      intro g
      obtain ⟨x,hx,ha⟩ := hf _ g A hm
      rcases mem_union.mp hx with h | h
      · exact (mem_sdiff.mp (hxy h)).2 ha
      obtain ⟨hne,ht'⟩ := mem_erase.mp h
      exact hne (mem_singleton.mp (hr (htr ▸ mem_inter.mpr ⟨ha,ht'⟩ : x ∈ R)))
    intro X hx Y hy e
    have sub : ∀ Z ∈ shadow^[r-l] C, Z ⊆ U := by
      intro Z hz
      obtain ⟨W,hw,hzw,_⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hz
      obtain ⟨A,_,rfl⟩ := mem_image.mp hw
      exact hzw.trans sdiff_subset
    have hX := sub X hx
    have hY := sub Y hy
    change X ∪ T.erase i = Y ∪ T.erase i at e
    ext x
    have := Finset.ext_iff.mp e x
    have g : x ∈ X → x ∉ T := fun h => mem_compl.mp (hX h)
    have f : x ∈ Y → x ∉ T := fun h => mem_compl.mp (hY h)
    simp at this
    tauto
  exact ⟨C,size,card,hs⟩

theorem opposite (hu : uniform F t) (hf : intersecting F) (ht : #T = 3)
    (hi : i ∈ T) (hr : R ⊆ {i}) (hk : 4 ≤ t) (hn : 2*t < n)
    (he : deficit F t T i ≤ (n-6).choose (t-2)) :
    #(traceFam F T R) * (n-6).choose (t-2) ≤
    deficit F t T i * (n-6).choose (t-3-#R) := by
  let r := n-3-(t-#R)
  let l := t-2
  have hR : #R ≤ 1 := by simpa using card_le_card hr
  obtain ⟨C,size,card,hs⟩ := opposite_shadow hu hf ht hi hr hk hn
  change uniform C r at size
  change #(shadow^[r-l] C) ≤ _ at hs
  have hlr : l ≤ r := by unfold l r; omega
  have hrk : r ≤ n-6 := by unfold r; omega
  have h := shadow_ratio (by unfold l; omega) hlr hrk (by omega) size (hs.trans he)
  have eq : (n-6).choose r = (n-6).choose (t-3-#R) := by
    rw [← Nat.choose_symm hrk, show n-6-r = t-3-#R by unfold r; omega]
  rw [card,eq] at h
  exact h.trans (Nat.mul_le_mul_right _ hs)

variable {a b c : Fin n}

private theorem avoid_count (hu : uniform F t) (ht : #T = 3)
    (h : T = {a,b,c}) (hab : a ≠ b) (hac : a ≠ c)
    (hk : 2 ≤ t) {E : ℕ} (hl : bound n t + E ≤ #(avoiding F a)) :
    deficit F t T a + E ≤ #(traceFam F T {b}) + #(traceFam F T {c}) + #(traceFam F T ∅) := by
  have ha : a ∈ T := by simp [h]
  have eq : T.erase a = {b,c} := by simp [h,hab,hac]
  have sub : avoiding F a ⊆ traceFam F T (T.erase a) ∪
      ((traceFam F T {b} ∪ traceFam F T {c}) ∪ traceFam F T ∅) := by
    intro X hx
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    rw [eq]
    simp only [mem_union,mem_traceFam,hm,true_and,h]
    by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
    · left; ext; simp; grind
    · right; left; left; ext; simp; grind
    · right; left; right; ext; simp; grind
    · right; right; ext; simp; grind
  have ub := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have := deficit_add hu ht ha hk
  omega

private theorem close_deficits {A B C E u v w x y z e : ℕ}
    (h : 2*C+B < E+A) (hu : u < A) (hv : v < A)
    (a : u+E ≤ y+z+e) (b : v+E ≤ x+z+e) (c : w+E ≤ x+y+e)
    (hx : x*A ≤ u*C) (hy : y*A ≤ v*C) (he : e*A ≤ u*B)
    (he' : e*A ≤ v*B) (hw : w ≤ A → z*A ≤ w*C ∧ e*A ≤ w*B) :
    x+y+z+e = 0 := by
  have p : 0 < A := by omega
  have xu : x ≤ C := Nat.le_of_mul_le_mul_right
    (hx.trans (by rw [mul_comm C]; exact Nat.mul_le_mul_right _ hu.le)) p
  have yv : y ≤ C := Nat.le_of_mul_le_mul_right
    (hy.trans (by rw [mul_comm C]; exact Nat.mul_le_mul_right _ hv.le)) p
  have eb : e ≤ B := Nat.le_of_mul_le_mul_right
    (he.trans (by rw [mul_comm B]; exact Nat.mul_le_mul_right _ hu.le)) p
  have pw : w < A := by omega
  obtain ⟨hz,he''⟩ := hw pw.le
  have eq : u+v+w = 0 := by
    by_contra! g
    have hh := Nat.mul_lt_mul_of_pos_right h (show 0 < u+v+w by omega)
    have gg := Nat.mul_le_mul_left E (show u+v+w ≤ 3*A by omega)
    have ha := Nat.mul_le_mul_right A a
    have hb := Nat.mul_le_mul_right A b
    have hc := Nat.mul_le_mul_right A c
    linarith only [hh,gg,ha,hb,hc,hx,hy,hz,he,he',he'']
  have gg : (x+y+z+e)*A ≤ 0*A := by
    rw [show u = 0 by omega] at hx he
    rw [show v = 0 by omega] at hy
    rw [show w = 0 by omega] at hz
    linarith
  exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right gg p)

def exclusive (F : Family n) (a b : Fin n) :=
  F.filter fun X => a ∈ X ∧ b ∉ X

private theorem first_deficit {A C : ℕ} (hu : uniform F t)
    (ht : #T = 3) (h : T = {a,b,c}) (hab : a ≠ b) (hac : a ≠ c)
    (hk : 2 ≤ t) (hs : bound n t + C < #(exclusive F b a) + A)
    (hm : #(avoiding (exclusive F b a) c) < C) : deficit F t T a < A := by
  have sub : exclusive F b a ⊆ traceFam F T (T.erase a) ∪ avoiding (exclusive F b a) c := by
    intro X hx
    obtain ⟨m,hb,ha⟩ := mem_filter.mp hx
    by_cases hc : c ∈ X
    · apply mem_union_left
      apply mem_traceFam.mpr
      refine ⟨m,?_⟩
      have eq : T.erase a = {b,c} := by simp [h,hab,hac]
      rw [eq,h]
      ext; simp; grind
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hc⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := deficit_add hu ht (show a ∈ T by simp [h]) hk
  omega

/-- Point-section reduction after a common point has been found in the
two exclusive links. All hypotheses are in counts. -/
theorem upper_of_common_point (hu : uniform F t) (hf : intersecting F)
    (hk : 4 ≤ t) (hn : 2*t < n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {E : ℕ} (hl : ∀ i, bound n t + E ≤ #(avoiding F i))
    (hd : 2*(n-6).choose (t-4)+(n-6).choose (t-3) < E+(n-6).choose (t-2))
    (h₁ : bound n t + (n-6).choose (t-4) < #(exclusive F b a) + (n-6).choose (t-2))
    (h₂ : bound n t + (n-6).choose (t-4) < #(exclusive F a b) + (n-6).choose (t-2))
    (g₁ : #(avoiding (exclusive F b a) c) < (n-6).choose (t-4))
    (g₂ : #(avoiding (exclusive F a b) c) < (n-6).choose (t-4)) :
    upper F {a,b,c} := by
  let T : Finset (Fin n) := {a,b,c}
  have ht : #T = 3 := by simp [T,hab,hac,hbc]
  have e₂ : T = {b,a,c} := by ext; simp [T]; tauto
  have e₃ : T = {c,a,b} := by ext; simp [T]; tauto
  have u := first_deficit hu ht rfl hab hac (by omega) h₁ g₁
  have v := first_deficit hu ht e₂ hab.symm hbc (by omega) h₂ g₂
  have opp (x : Fin n) (hx : x ∈ T) (h : deficit F t T x ≤ (n-6).choose (t-2)) :=
    And.intro (opposite hu hf ht hx (Subset.refl {x}) hk hn h)
      (opposite hu hf ht hx (empty_subset _) hk hn h)
  simp only [card_empty,card_singleton,Nat.sub_zero,Nat.sub_sub] at opp
  have g := opp a (by simp [T]) u.le
  have j := opp b (by simp [T]) v.le
  have eq := close_deficits hd u v
    (avoid_count hu ht rfl hab hac (by omega) (hl a))
    (avoid_count hu ht e₂ hab.symm hbc (by omega) (hl b))
    (avoid_count hu ht e₃ hac.symm hbc.symm (by omega) (hl c))
    g.1 j.1 g.2 j.2 (opp c (by simp [T]))
  intro X hx
  change 2 ≤ #(X ∩ T)
  by_contra! h
  have pos (R : Finset (Fin n)) (hr : X ∩ T = R) : 0 < #(traceFam F T R) :=
    card_pos.mpr ⟨X,mem_traceFam.mpr ⟨hx,hr⟩⟩
  rcases (show #(X ∩ T) = 0 ∨ #(X ∩ T) = 1 by omega) with h0 | h1
  · have := pos _ (card_eq_zero.mp h0)
    omega
  obtain ⟨x,he⟩ := card_eq_one.mp h1
  have hmem : x ∈ T := (mem_inter.mp (show x ∈ X ∩ T by rw [he]; simp)).2
  have := pos _ he
  simp [T] at hmem
  rcases hmem with rfl | rfl | rfl <;> omega

end FranklWang
