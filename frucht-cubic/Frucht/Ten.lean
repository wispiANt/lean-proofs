module

public import Frucht.Witness
public import Frucht.ShortCycle

@[expose] public section

namespace Frucht

/-- In vertex order A, B, C, D, E, F, G, H, J, K, the four classes are
ABCD, EF, GH, and JK. -/
def witness10Class (v : Fin 10) : Fin 4 :=
  ([0, 0, 0, 0, 1, 1, 2, 2, 3, 3] : List (Fin 4)).getD v.val 0

/-- The shortest-cycle triple for each of the four classes. -/
def witness10ClassTriple (c : Fin 4) : List Nat :=
  ([[3, 4, 5], [3, 5, 6], [4, 5, 6], [4, 5, 5]] : List (List Nat)).getD c.val []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- W6: the exact triple table of the ten-vertex witness. -/
theorem witness10_triple (v : Fin 10) :
    shortestCycleTriple witness10 v = witness10ClassTriple (witness10Class v) := by
  fin_cases v <;> decide +kernel

theorem witness10_classTriple_injective : Function.Injective witness10ClassTriple := by
  show ∀ a b, witness10ClassTriple a = witness10ClassTriple b → a = b
  decide

theorem witness10_class_map (e : witness10 ≃g witness10) (v : Fin 10) :
    witness10Class (e v) = witness10Class v := by
  apply witness10_classTriple_injective
  rw [← witness10_triple, ← witness10_triple, shortestCycleTriple_map e]

theorem witness10_class_GH : ∀ x : Fin 10,
    witness10Class x = witness10Class 6 → x = 6 ∨ x = 7 := by decide

theorem witness10_eq_one_of_fix_G (e : witness10 ≃g witness10)
    (hG : e 6 = 6) : e = 1 := by
  have hH : e 7 = 7 := by
    rcases witness10_class_GH (e 7) (witness10_class_map e 7) with h | h
    · exact False.elim ((by decide : (7 : Fin 10) ≠ 6) (e.injective (h.trans hG.symm)))
    · exact h
  have fixNeighbor (a b : Fin 10) (ha : e a = a) (hab : witness10.Adj a b)
      (huniq : ∀ x, witness10.Adj a x → witness10Class x = witness10Class b → x = b) :
      e b = b := by
    apply huniq (e b) _ (witness10_class_map e b)
    rw [← ha]
    exact e.map_rel_iff.mpr hab
  have hA : e 0 = 0 := fixNeighbor 6 0 hG (by decide) (by decide)
  have hB : e 1 = 1 := fixNeighbor 7 1 hH (by decide) (by decide)
  have hE : e 4 = 4 := fixNeighbor 7 4 hH (by decide) (by decide)
  have hF : e 5 = 5 := fixNeighbor 6 5 hG (by decide) (by decide)
  have hJ : e 8 = 8 := fixNeighbor 6 8 hG (by decide) (by decide)
  have hK : e 9 = 9 := fixNeighbor 7 9 hH (by decide) (by decide)
  have hC : e 2 = 2 := fixNeighbor 0 2 hA (by decide) (by decide)
  have hD : e 3 = 3 := fixNeighbor 1 3 hB (by decide) (by decide)
  ext v : 1
  change e v = v
  fin_cases v
  exacts [hA, hB, hC, hD, hE, hF, hG, hH, hJ, hK]

theorem witness10_swap_sq : witness10Swap * witness10Swap = 1 := by
  ext v : 1
  exact witness10_swap_involutive v

/-- W9: every automorphism is the identity or the specified involution. -/
theorem witness10_aut_cases (e : witness10 ≃g witness10) : e = 1 ∨ e = witness10Swap := by
  rcases witness10_class_GH (e 6) (witness10_class_map e 6) with h | h
  · exact Or.inl (witness10_eq_one_of_fix_G e h)
  · right
    have hcomp : witness10Swap * e = 1 := by
      apply witness10_eq_one_of_fix_G
      change witness10Swap (e 6) = 6
      rw [h]
      rfl
    calc
      e = (witness10Swap * witness10Swap) * e := by rw [witness10_swap_sq, one_mul]
      _ = witness10Swap := by rw [mul_assoc, hcomp, mul_one]

/-- W11: identify the full automorphism group with any group of order two. -/
noncomputable def witness10_aut_mulEquiv (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G = 2) : (witness10 ≃g witness10) ≃* G := by
  classical
  letI := Fintype.ofFinite G
  let e : G ≃ Fin 2 := Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hG)
  let a := e.symm (e 1 + 1)
  have ha : a ≠ 1 := by
    intro h
    have h' : e 1 + 1 = e 1 := by simpa [a] using congrArg e h
    exact (by decide : ∀ x : Fin 2, x + 1 ≠ x) (e 1) h'
  have casesG (x : G) : x = 1 ∨ x = a := by
    have h : ∀ u v : Fin 2, v = u ∨ v = u + 1 := by decide
    exact (h (e 1) (e x)).imp (fun hx => e.injective hx)
      (fun hx => e.injective (by simpa [a] using hx))
  have haa : a * a = 1 := by
    rcases casesG (a * a) with h | h
    · exact h
    · exact False.elim (ha (mul_right_cancel (h.trans (one_mul a).symm)))
  let toG : (witness10 ≃g witness10) → G := fun f => if f = 1 then 1 else a
  let toAut : G → (witness10 ≃g witness10) := fun x => if x = 1 then 1 else witness10Swap
  refine ⟨⟨toG, toAut, ?_, ?_⟩, ?_⟩
  · intro f
    rcases witness10_aut_cases f with rfl | rfl <;> simp [toG, toAut, ha, witness10_swap_ne_one]
  · intro x
    rcases casesG x with rfl | rfl <;> simp [toG, toAut, ha, witness10_swap_ne_one]
  · intro f g
    rcases witness10_aut_cases f with rfl | rfl <;>
      rcases witness10_aut_cases g with rfl | rfl <;>
      simp [toG, witness10_swap_ne_one, witness10_swap_sq, haa]

#print axioms witness10_triple
#print axioms witness10_classTriple_injective
#print axioms witness10_aut_cases
#print axioms witness10_aut_mulEquiv

end Frucht
