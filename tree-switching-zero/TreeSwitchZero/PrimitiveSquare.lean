module

public import TreeSwitchZero.PrimitivePolynomial

@[expose] public section


/-!
# The polynomial square-zero identity

Wu–Yang Proposition 3.1(i) in the additive coefficient model. The
coefficient hypotheses are d² = 0, anticommutation of d with wedge by
each closed one-form, and alternation of the wedge operators.
-/

namespace TreeSwitchZero.Primitive.Poly

open Finsupp
variable {ι M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Pair off the ordered off-diagonal terms without dividing by two. -/
lemma alternating_sum (s : Finset ι) (f : ι → ι → P)
    (diag : ∀ i, f i i = 0) (anti : ∀ i j, f i j + f j i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, diag, zero_add, Finset.sum_add_distrib, ih, add_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => anti i j

lemma wedge_square (s : Finset ι) (w : ι → M →+ N) (v : ι → N →+ P)
    (diag : ∀ i x, v i (w i x) = 0)
    (anti : ∀ i j x, v i (w j x) + v j (w i x) = 0) (x : Poly ι M) :
    wedge s v (wedge s w x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a y x _ _ ih =>
    rw [map_add, map_add, ih, add_zero, wedge_single, map_sum]
    simp only [wedge_single]
    apply alternating_sum
    · intro i
      rw [diag, single_zero]
    · intro i j
      rw [add_right_comm a, ← single_add, anti, single_zero]

lemma mixed (s : Finset ι) (d : M →+ N) (e : N →+ P)
    (w : ι → M →+ N) (v : ι → N →+ P)
    (h : ∀ i x, e (w i x) + v i (d x) = 0) (x : Poly ι M) :
    lift e (wedge s w x) + wedge s v (lift d x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a y x _ _ ih =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ih, add_zero]
    rw [wedge_single, map_sum, lift_single, wedge_single, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [lift_single, ← single_add, h, single_zero]

theorem twisted_square (s : Finset ι) (d : M →+ N) (e : N →+ P)
    (w : ι → M →+ N) (v : ι → N →+ P)
    (dd : ∀ x, e (d x) = 0)
    (dw : ∀ i x, e (w i x) + v i (d x) = 0)
    (diag : ∀ i x, v i (w i x) = 0)
    (anti : ∀ i j x, v i (w j x) + v j (w i x) = 0) (x : Poly ι M) :
    (twisted s e v).D ((twisted s d w).D x) = 0 := by
  have h : lift e (lift d x) = 0 := by
    ext a
    exact dd (x a)
  change lift e (lift d x + wedge s w x) + wedge s v (lift d x + wedge s w x) = 0
  rw [map_add, map_add, h, zero_add, wedge_square s w v diag anti, add_zero]
  exact mixed s d e w v dw x


end TreeSwitchZero.Primitive.Poly
