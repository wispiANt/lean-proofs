module
public import CameronGreedy.Cut
import Mathlib.Tactic.Linarith

@[expose] public section
namespace CameronGreedy
open Finset
variable {n r : ℕ} (B : Finset (Point n r)) (x : Point n r)

def cells := (univ.image (column B)).card

theorem active_cells (h : ¬ IsBase (sym n) B) : cells B < n := by
  have k := card_image_le (s := univ) (f := column B)
  rw [card_univ, Fintype.card_fin] at k
  refine lt_of_le_of_ne k ?_
  intro e
  apply h
  rw [sym_base_iff]
  have hi : Set.InjOn (column B) (univ : Finset (Fin n)) :=
    injOn_of_card_image_eq (by rw [card_univ, Fintype.card_fin]; exact e)
  exact fun i j hij => hi (mem_univ i) (mem_univ j) hij

theorem refine_eq (i j : Fin n) :
    column (insert x B) i = column (insert x B) j ↔
      (i ∈ x.val ↔ j ∈ x.val) ∧ column B i = column B j := by
  rw [column_eq, column_eq, forall_mem_insert]

theorem refine_card (S : Finset (Fin n)) :
    (S.image (column B)).card ≤ (S.image (column (insert x B))).card := by
  apply card_le_card_of_surjOn (fun u => u ∩ B)
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  refine ⟨_,mem_image_of_mem _ hi,?_⟩
  ext y
  simp [column]
  tauto

theorem refine_count (i : Fin n) : countIn (insert x B) univ i =
    if i ∈ x.val then countIn B x.val i else countIn B x.valᶜ i := by
  unfold countIn
  split
  · next h =>
    congr 1
    ext j
    simp [refine_eq,h]
  · next h =>
    congr 1
    ext j
    simp [refine_eq,h]

theorem all_single (h : ∀ i, countIn B univ i ≤ 1) : IsBase (sym n) B := by
  rw [sym_base_iff]
  intro i j e
  exact card_le_one.mp (h j) i (mem_filter.mpr ⟨mem_univ _,e⟩)
    j (mem_filter.mpr ⟨mem_univ _,rfl⟩)

def Bounded (M : ℝ) := ∀ i, (countIn B univ i : ℝ) ≤ M

theorem small_step {s M : ℝ} (h : Cut B x.val s) (hm : Bounded B M)
    (hs : M < 2*s+1) (ha : ¬ IsBase (sym n) (insert x B)) :
    cells B + r ≤ cells (insert x B) := by
  have one (i) : countIn B x.val i ≤ 1 := by
    by_contra! k
    have f : (2:ℝ) ≤ countIn B x.val i := by exact_mod_cast k
    have e := hm i
    rw [← count_add B x.val i, Nat.cast_add] at e
    linarith only [e,hs,(h.2 i).1, f, mul_le_mul_of_nonneg_left f (show 0 ≤ s by linarith [h.1])]
  have hgt : 1 < s := by
    by_contra! k
    have eq : s = 1 := le_antisymm k h.1
    subst s
    apply ha
    apply all_single
    intro i
    rw [refine_count]
    split
    · exact one i
    by_cases hz : countIn B x.val i = 0
    · have a := (h.2 i).2
      rw [hz, Nat.cast_zero, zero_add, one_mul] at a
      exact_mod_cast a
    have a := hm i
    rw [← count_add B x.val i, Nat.cast_add] at a
    have b : (countIn B x.val i : ℝ) + countIn B x.valᶜ i < 3 := by linarith
    have : countIn B x.val i + countIn B x.valᶜ i < 3 := by exact_mod_cast b
    omega
  have outside (i) (hi : i ∈ x.val) : ∃ j ∈ x.valᶜ, column B j = column B i := by
    have a := (h.2 i).1
    have b : countIn B x.val i = 1 := le_antisymm (one i) (count_pos B _ _ hi)
    rw [b,Nat.cast_one,mul_one] at a
    have c : (0:ℝ) < countIn B x.valᶜ i := by linarith
    have d : 0 < countIn B x.valᶜ i := by exact_mod_cast c
    obtain ⟨j,hj⟩ := card_pos.mp d
    exact ⟨j,mem_filter.mp hj⟩
  have sub : univ.image (column B) ⊆ x.valᶜ.image (column B) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    by_cases hi : i ∈ x.val
    · exact mem_image.mpr (outside i hi)
    exact mem_image_of_mem _ (mem_compl.mpr hi)
  have inj : Set.InjOn (column (insert x B)) x.val := by
    intro i hi j hj e
    exact card_le_one.mp (one j) i (mem_filter.mpr ⟨hi,((refine_eq B x i j).mp e).2⟩)
      j (mem_filter.mpr ⟨hj,rfl⟩)
  have dis : Disjoint (x.valᶜ.image (column (insert x B))) (x.val.image (column (insert x B))) := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,hij⟩ := mem_image.mp hv
    exact mem_compl.mp hi (((refine_eq B x j i).mp hij).1.mp hj)
  unfold cells
  conv_rhs => rw [← union_compl x.val, union_comm, image_union, card_union_of_disjoint dis,
    card_image_of_injOn inj, x.property]
  exact Nat.add_le_add_right ((card_le_card sub).trans (refine_card B x _)) _

end CameronGreedy
