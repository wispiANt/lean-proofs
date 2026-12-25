module

public import Shen.Long.Halving.Pairs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset

variable {I X : Type} [Fintype I] [Fintype X] {d : ℕ}

structure Coloring (F : Bool → I → Equiv.Perm X) (v : Edge I X → Fin d → ℝ)
    (B : Finset (Edge I X)) (f : Edge I X → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ f e
  binary : ∀ e ∉ B, f e = 0 ∨ f e = 1
  alternate : ∀ e ∉ B, step F e ∉ B → f e + f (step F e) = 1
  half : ∀ j, (∑ e, f e * v e j) = (∑ e, v e j) / 2

variable {F : Bool → I → Equiv.Perm X} {v : Edge I X → Fin d → ℝ}
variable {B : Finset (Edge I X)} {f : Edge I X → ℝ}

theorem Coloring.other (h : Coloring F v B f) (hu : ∀ e, f e ≤ 1) :
    Coloring F v B (fun e => 1 - f e) := by
  refine ⟨fun e => sub_nonneg.mpr (hu e), ?_, ?_, ?_⟩
  · intro e he
    rcases h.binary e he with h|h <;> simp [h]
  · intro e he hn
    linarith [h.alternate e he hn]
  · intro j
    simp only [sub_mul, one_mul, sum_sub_distrib,h.half j]
    ring

/-- Charge discarded fractional lengths and replacement edges together. -/
structure Choice (F : Bool → I → Equiv.Perm X) (v : Edge I X → Fin d → ℝ)
    (B S : Finset (Edge I X)) (f : Edge I X → ℝ) : Prop where
  color : Coloring F v B f
  mem : ∀ e, e ∈ S ↔ e ∉ B ∧ f e = 1
  cost : (∑ e ∈ B, f e) + ((Fintype.card (I × X) : ℝ) - S.card) ≤ B.card

theorem choose_color (h : Coloring F v B f) (hu : ∀ e, f e ≤ 1) :
    ∃ S g, Choice F v B S g := by
  classical
  let S := univ.filter fun e => e ∉ B ∧ f e = 1
  let T := univ.filter fun e => e ∉ B ∧ 1 - f e = 1
  have ms (e) : e ∈ S ↔ e ∉ B ∧ f e = 1 := by simp [S]
  have mt (e) : e ∈ T ↔ e ∉ B ∧ 1 - f e = 1 := by simp [T]
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro e he hf
    have := (mt e).mp hf
    simp [(ms e).mp he |>.2] at this
  have eq : S ∪ T = univ \ B := by
    ext e
    simp only [mem_union, ms, mt, mem_sdiff, mem_univ, true_and]
    by_cases he : e ∈ B
    · simp [he]
    rcases h.binary _ he with h0|h0 <;> simp [he,h0]
  have cnt : S.card + T.card + B.card = 2 * Fintype.card (I × X) := by
    rw [← card_union_of_disjoint dis, eq,card_sdiff_add_card_eq_card (subset_univ _)]
    simp [Edge, Fintype.card_prod]
  have c : (S.card : ℝ) + T.card + B.card = 2 * (Fintype.card (I × X) : ℝ) := by
    exact_mod_cast cnt
  by_cases good : (∑ e ∈ B, f e) + ((Fintype.card (I × X) : ℝ) - S.card) ≤ B.card
  · exact ⟨S,f,h,ms,good⟩
  refine ⟨T,_,h.other hu,mt,?_⟩
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith

end BrualdiShen.Long.Halving
