module

public import Shen.Structure.Correction.Span
public import Shen.Structure.Correction.Switch
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical
variable {r c : ℕ} {A : Board r c}

/-- Columns in which the partner of v differs from P₀. -/
def dirty (P₀ P : Matching A) (v : Fin r) : Finset (Fin c) :=
  univ.filter fun x => P.mate x v ≠ P₀.mate x v

/-- Greedy realization of a filling. T bounds the original supply of every
listed square, and at most B columns are ever changed at one row. -/
theorem realize (hs : ∀ i x, IsSign (A i x)) (P₀ : Matching A) {T B : ℕ} (hB : 2*B < T) :
    ∀ (Λ : List (Corner r)) (P : Matching A),
      (∀ q ∈ Λ, q.1 ≠ q.2.1 ∧ T ≤ (univ.filter fun x => A q.1 x = 1 ∧ A q.2.1 x = 1 ∧
        P₀.mate x q.1 = q.2.2.1 ∧ P₀.mate x q.2.1 = q.2.2.2).card) →
      (∀ i j, P.skew i j = (Λ.map corners).sum i j) →
      (∀ v, (dirty P₀ P v).card + Λ.countP (fun q => Touch v q) ≤ B) →
      ∃ P' : Matching A, ∀ i j, P'.skew i j = 0 := by
  intro Λ
  induction Λ with
  | nil => exact fun P _ h _ => ⟨P,fun i j => by simpa using h i j⟩
  | cons q Λ ih =>
    intro P hq hsum hd
    obtain ⟨i,i',j,j'⟩ := q
    obtain ⟨ne,sup⟩ := hq _ List.mem_cons_self
    dsimp only at ne sup
    have ex : ∃ x, x ∈ (univ.filter fun x => A i x = 1 ∧ A i' x = 1 ∧
        P₀.mate x i = j ∧ P₀.mate x i' = j') \ (dirty P₀ P i ∪ dirty P₀ P i') := by
      by_contra hn
      push Not at hn
      have sub := card_le_card fun x hx => by_contra fun k => hn x (mem_sdiff.mpr ⟨hx,k⟩)
      have := card_union_le (dirty P₀ P i) (dirty P₀ P i')
      have h1 := hd i
      have h2 := hd i'
      omega
    obtain ⟨x,hx⟩ := ex
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨a,a',e,e'⟩ := (mem_filter.mp hx).2
    simp only [dirty,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hx'
    have m := hx'.1.trans e
    have m' := hx'.2.trans e'
    have h : A i x = A i' x := a.trans a'.symm
    refine ih (P.switch x i i' h ne) (fun q h => hq q (List.mem_cons_of_mem _ h)) ?_ ?_
    · intro u v
      rw [P.switch_skew h ne (hs i x),hsum u v,a,m,m']
      simp only [List.map_cons,List.sum_cons,Pi.add_apply,corners]
      rw [arc_rev i' j,arc_rev i j']
      simp only [arc,Pi.neg_apply]
      omega
    · intro v
      have hv := hd v
      rw [List.countP_cons] at hv
      by_cases t : Touch v (i,i',j,j')
      · have sub : dirty P₀ (P.switch x i i' h ne) v ⊆ insert x (dirty P₀ P v) := by
          intro y hy
          by_cases hxy : y = x
          · exact mem_insert.mpr (.inl hxy)
          · have hy := (mem_filter.mp hy).2
            rw [P.switch_other h ne hxy] at hy
            exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hy⟩))
        have := (card_le_card sub).trans (card_insert_le _ _)
        simp only [t,decide_true,↓reduceIte] at hv
        omega
      · have sub : dirty P₀ (P.switch x i i' h ne) v ⊆ dirty P₀ P v := by
          intro y hy
          have hy := (mem_filter.mp hy).2
          simp only [Touch,not_or] at t
          by_cases hxy : y = x
          · subst hxy
            rw [P.switch_fixed h ne t.1 t.2.1 (by rw [m]; exact t.2.2.1)
              (by rw [m']; exact t.2.2.2)] at hy
            exact mem_filter.mpr ⟨mem_univ _,hy⟩
          · rw [P.switch_other h ne hxy] at hy
            exact mem_filter.mpr ⟨mem_univ _,hy⟩
        have := card_le_card sub
        omega

end BrualdiShen.Crossing
