module

public import Weighted.Shift

@[expose] public section
open Finset UniformEMC
namespace Weighted
variable {n : ℕ} {V X Y : PointSet n} {F G : Family n}

def initial (V : PointSet n) (i : Fin n) := V.filter (· ≤ i)
def first (V : PointSet n) (r : ℕ) := V.filter fun i => #(initial V i) ≤ r

lemma prefix_sub {i j : Fin n} (h : i ≤ j) : initial V i ⊆ initial V j := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans h⟩

lemma prefix_first {i : Fin n} {r : ℕ} (h : #(initial V i) ≤ r) :
    initial V i ⊆ first V r := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
    (card_le_card (prefix_sub (V := V) (mem_filter.mp hx).2)).trans h⟩

lemma first_le (V : PointSet n) (r : ℕ) : #(first V r) ≤ r := by
  rcases eq_empty_or_nonempty (first V r) with h|h
  · simp [h]
  have m := mem_filter.mp (max'_mem _ h)
  exact (card_le_card (show first V r ⊆ initial V ((first V r).max' h) from
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,le_max' _ x hx⟩)).trans m.2

def Closed (G : Family n) (V : PointSet n) :=
  ∀ i ∈ V, ∀ j ∈ V, i < j → shift i j G = G

def Fits (V X Y : PointSet n) :=
  ∀ y ∈ X ∩ Y, y ∈ V ∧ #(initial V y ∩ X) + #(initial V y ∩ Y) ≤ #(initial V y)

lemma vacancy {P : PointSet n} {y : Fin n} (hy : y ∈ X ∩ Y) (yp : y ∈ P)
    (fit : #(P ∩ X) + #(P ∩ Y) ≤ #P) : ∃ i ∈ P, i ∉ X ∧ i ∉ Y := by
  by_contra! h
  have s : P ⊆ P ∩ X ∪ P ∩ Y := by
    intro i hi
    simp only [mem_union,mem_inter,hi,true_and]
    exact or_iff_not_imp_left.mpr (h _ hi)
  have m := mem_inter.mp hy
  have b := card_pos.mpr (show ((P ∩ X) ∩ (P ∩ Y)).Nonempty from
    ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨yp,m.1⟩,mem_inter.mpr ⟨yp,m.2⟩⟩⟩)
  have := card_union_add_card_inter (P ∩ X) (P ∩ Y)
  have := card_le_card s
  omega

theorem collision (h : Cross F G) (c : Closed G V) (hx : X ∈ F) (hy : Y ∈ G) :
    ¬Fits V X Y := by
  intro fits
  induction hw : #(X ∩ Y) using Nat.strong_induction_on generalizing Y with
  | _ w ih =>
    subst w
    have ne := not_disjoint_iff_nonempty_inter.mp (h X hx Y hy)
    let y := (X ∩ Y).min' ne
    have m : y ∈ X ∩ Y := min'_mem _ ne
    obtain ⟨yv,b⟩ := fits y m
    obtain ⟨i,ip,ix,iy⟩ := vacancy (P := initial V y) m (mem_filter.mpr ⟨yv,le_rfl⟩) b
    obtain ⟨iv,le⟩ := mem_filter.mp ip
    obtain ⟨yx,yy⟩ := mem_inter.mp m
    have lt : i < y := lt_of_le_of_ne le (by grind)
    let Z := insert i (Y.erase y)
    have z : Z ∈ G := by
      by_contra e
      have l : shiftSet i y Y = Z := ite_eq_left ⟨yy,iy⟩
      rw [← l] at e
      exact e ((c i iv y yv lt) ▸ mem_shift.mpr (Or.inr ⟨Y,hy,e,rfl⟩))
    have sub : X ∩ Z ⊆ (X ∩ Y).erase y := by
      intro j hj
      simp only [Z,mem_inter,mem_insert,mem_erase] at hj ⊢
      grind only
    have l := card_le_card sub
    rw [card_erase_of_mem m] at l
    have pos := card_pos.mpr ne
    apply ih _ (by omega : #(X ∩ Z) < #(X ∩ Y)) z _ rfl
    intro j hj
    have u := (mem_erase.mp (sub hj)).2
    have yj : y ≤ j := min'_le _ _ u
    obtain ⟨jv,q⟩ := fits j u
    refine ⟨jv,le_trans (Nat.add_le_add_left ?_ _) q⟩
    have eq : initial V j ∩ Z = insert i ((initial V j ∩ Y).erase y) := by
      have ii : i ∈ initial V j := mem_filter.mpr ⟨iv,le.trans yj⟩
      ext a
      simp only [Z,mem_inter,mem_insert,mem_erase]
      grind only
    have a := card_insert_le i ((initial V j ∩ Y).erase y)
    have ym : y ∈ initial V j ∩ Y := mem_inter.mpr ⟨mem_filter.mpr ⟨yv,yj⟩,yy⟩
    rw [card_erase_of_mem ym] at a
    have := card_pos.mpr (show (initial V j ∩ Y).Nonempty from
      ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨yv,yj⟩,yy⟩⟩)
    rw [eq]
    omega
end Weighted
