module

public import TreeSwitchZero.PrimitivePolynomial
public import Mathlib.Algebra.Module.Basic

@[expose] public section


/-!
# Clearing a scalar parameter polynomial

The multiplication maps of Wu–Yang Lemma 3.4 for the additive polynomial
model. The highest homogeneous part acts by keeping exactly those
monomials of the multiplier whose degree reaches the support maximum.
-/

namespace TreeSwitchZero.Primitive.Poly

open Finsupp
noncomputable section
variable {ι R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Multiply by the scalar monomial with exponent a and coefficient r. -/
def term (a : ι →₀ ℕ) (r : R) : Poly ι M →+ Poly ι M :=
  liftAddHom fun b =>
    { toFun := fun x => single (a+b) (r • x)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add, single_add] }

lemma term_single (a b : ι →₀ ℕ) (r : R) (x : M) :
    term a r (single b x) = single (a+b) (r • x) := by
  rw [term, liftAddHom_apply_single]
  rfl

lemma part_term (a : ι →₀ ℕ) (r : R) (x : Poly ι M) (i : ℕ) (hi : degree a ≤ i) :
    part i (term a r x) = term a r (part (i - degree a) x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add b y x _ _ ih =>
    rw [map_add, map_add, ih, map_add, map_add, term_single, part_single, part_single, map_add]
    have hh : degree a + degree b = i ↔ degree b = i - degree a := by omega
    simp only [hh]
    split
    · rw [term_single]
    rw [map_zero]

lemma term_commute (a : ι →₀ ℕ) (r : R) (s : Finset ι)
    (d : M →+ N) (w : ι → M →+ N)
    (hd : ∀ t : R, ∀ x, d (t • x) = t • d x)
    (hw : ∀ i, ∀ t : R, ∀ x, w i (t • x) = t • w i x) (x : Poly ι M) :
    (twisted s d w).D (term a r x) = term a r ((twisted s d w).D x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add b y x _ _ ih =>
    rw [map_add, map_add, ih, map_add, map_add]
    apply congrArg (· + _)
    change lift d (term a r (single b y)) + wedge s w (term a r (single b y)) =
      term a r (lift d (single b y) + wedge s w (single b y))
    simp only [term_single, lift_single, wedge_single, hd, hw, map_add, map_sum, add_assoc]

/-- Summing only over S allows use of the same definition for both the
whole multiplier and its highest homogeneous component. -/
def multiply (q : Poly ι R) (S : Finset (ι →₀ ℕ)) : Poly ι M →+ Poly ι M where
  toFun x := ∑ a ∈ S, term a (q a) x
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

lemma multiply_apply (q : Poly ι R) (S : Finset (ι →₀ ℕ)) (x : Poly ι M) :
    multiply q S x = ∑ a ∈ S, term a (q a) x := rfl

def maxDegree (q : Poly ι R) := q.support.sup degree

lemma degree_le_maxDegree (q : Poly ι R) {a : ι →₀ ℕ} (ha : a ∈ q.support) :
    degree a ≤ maxDegree q := Finset.le_sup ha

/-- Multiplication on source and target of a polynomial differential.
The scalar denominator is independent of the original x variables. -/
def denominator (q : Poly ι R) (s : Finset ι) (d : M →+ N) (w : ι → M →+ N)
    (hd : ∀ t : R, ∀ x, d (t • x) = t • d x)
    (hw : ∀ i, ∀ t : R, ∀ x, w i (t • x) = t • w i x) :
    Denominator (twisted s d w) where
  j := maxDegree q
  source := multiply q q.support
  target := multiply q q.support
  top := multiply q (q.support.filter fun a => degree a = maxDegree q)
  commute := by
    intro x
    rw [multiply_apply, map_sum, multiply_apply]
    exact Finset.sum_congr rfl fun a _ => term_commute _ _ _ _ _ hd hw x
  bound := by
    intro n y hy i hi
    change part i (multiply q q.support y) = 0
    rw [multiply_apply, map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    have h := degree_le_maxDegree q ha
    have he : part (i - degree a) y = 0 := hy _ (by omega)
    rw [part_term _ _ _ _ (by omega), he, map_zero]
  lead := by
    intro n y hy
    change part (n + maxDegree q) (multiply q q.support y) =
      multiply q (q.support.filter fun a => degree a = maxDegree q) (part n y)
    rw [multiply_apply, map_sum, multiply_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    have h := degree_le_maxDegree q ha
    rw [part_term _ _ _ _ (by omega)]
    split
    · rw [show n + maxDegree q - degree a = n by omega]
    · have he : part (n + maxDegree q - degree a) y = 0 := hy _ (by omega)
      rw [he, map_zero]

end
end TreeSwitchZero.Primitive.Poly
