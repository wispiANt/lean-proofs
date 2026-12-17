module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the degree from a product of linear factors

Let W = X^p - X and let F have multiplicities given by the values of h.
The logarithmic derivative identity W F' = -F h computes the degree of F'
directly. The identity follows from interpolation at the p elements of the field.
-/

noncomputable section
open Polynomial

namespace RangeGap

variable {p : ℕ} [hp : Fact p.Prime]

def rootProduct (h : (ZMod p)[X]) : (ZMod p)[X] :=
  ∏ a : ZMod p, (X - C a) ^ (h.eval a).val

theorem prod_monic (h : (ZMod p)[X]) : (rootProduct h).Monic :=
  monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C a).pow _

theorem prod_natDegree (h : (ZMod p)[X]) (hsum : ∑ a : ZMod p, (h.eval a).val = p) :
    (rootProduct h).natDegree = p := by
  unfold rootProduct
  rw [natDegree_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow _)]
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hsum

theorem W_natDegree : (X ^ p - X : (ZMod p)[X]).natDegree = p := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  exact hp.out.one_lt

theorem W_ne : (X ^ p - X : (ZMod p)[X]) ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [W_natDegree]; exact hp.out.pos)

theorem derivative_W : derivative (X ^ p - X : (ZMod p)[X]) = -1 := by
  rw [derivative_sub, derivative_X_pow, ZMod.natCast_self, C_0, zero_mul, derivative_X, zero_sub]

/-- If W = (X - a) Qₐ then Qₐ takes the value -1 at a and zero elsewhere. -/
private theorem interpolate (h : (ZMod p)[X]) (hlt : h.natDegree < p)
    (Q : ZMod p → (ZMod p)[X]) (hQ : ∀ a, X ^ p - X = (X - C a) * Q a) :
    ∑ a, C (h.eval a) * Q a = -h := by
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := ZMod p)) ?_ ?_
  · intro b
    change eval b _ = _
    rw [eval_sub, eval_neg, eval_finsetSum, Finset.sum_eq_single b]
    · have hd := congrArg (fun f : (ZMod p)[X] => eval b (derivative f)) (hQ b)
      simp only [derivative_W, derivative_mul, derivative_X_sub_C, eval_add, eval_mul,
        eval_one, eval_neg, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
        one_mul] at hd
      rw [eval_mul, eval_C, ← hd, mul_neg_one, sub_self]
    · intro a _ hab
      have ha := congrArg (eval b) (hQ a)
      simp only [eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self, eval_mul, eval_C] at ha
      have hzero := (mul_eq_zero.mp ha.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
      rw [eval_mul, hzero, mul_zero]
    · simp
  · rw [ZMod.card]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p - 1) ?_) (by omega)
      intro a _
      have hn : Q a ≠ 0 := by
        intro he
        exact W_ne (p := p) (by rw [hQ a, he, mul_zero])
      have hd := congrArg natDegree (hQ a)
      rw [W_natDegree, natDegree_mul (monic_X_sub_C a).ne_zero hn, natDegree_X_sub_C] at hd
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C]
      omega
    · rwa [natDegree_neg]

/-- A product rule with the common denominator W already cleared. -/
private theorem cleared_prod (W : (ZMod p)[X]) (f g : ZMod p → (ZMod p)[X])
    (hf : ∀ a, W * derivative (f a) = f a * g a) (s : Finset (ZMod p)) :
    W * derivative (∏ a ∈ s, f a) = (∏ a ∈ s, f a) * ∑ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul]
    calc
      _ = W * derivative (f a) * (∏ b ∈ s, f b) +
          f a * (W * derivative (∏ b ∈ s, f b)) := by ring
      _ = _ := by rw [hf a, ih]; ring

theorem prod_derivative (h : (ZMod p)[X]) (hlt : h.natDegree < p) :
    (X ^ p - X) * derivative (rootProduct h) = -(rootProduct h * h) := by
  have hdiv : ∀ a : ZMod p, X - C a ∣ X ^ p - X := by
    intro a
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self]
  choose Q hQ using hdiv
  rw [← mul_neg, ← interpolate h hlt Q hQ]
  unfold rootProduct
  apply cleared_prod
  intro a
  have aux (n : ℕ) : (X ^ p - X) * derivative ((X - C a) ^ n) =
      (X - C a) ^ n * (C (n : ZMod p) * Q a) := by
    rw [hQ a, derivative_X_sub_C_pow]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  simpa only [ZMod.natCast_zmod_val] using aux (h.eval a).val

/-- For a polynomial of positive degree below p, the leading term survives differentiation. -/
theorem degree_of_derivative {g : (ZMod p)[X]} (hlt : g.natDegree < p)
    (hne : derivative g ≠ 0) : g.natDegree = (derivative g).natDegree + 1 := by
  have hpos : g.natDegree ≠ 0 := fun h => hne (derivative_of_natDegree_zero h)
  have hcast : (g.natDegree : ZMod p) ≠ 0 := by
    intro he
    exact hpos (by rw [← ZMod.val_natCast_of_lt hlt, he, ZMod.val_zero])
  have hc : (derivative g).coeff (g.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega), coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hpos)))
      hcast
  have := le_natDegree_of_ne_zero hc
  have := natDegree_derivative_le g
  omega

theorem degree_shift (h : (ZMod p)[X]) (hpos : 0 < h.natDegree) (hlt : h.natDegree < p)
    (hsum : ∑ a : ZMod p, (h.eval a).val = p) :
    (derivative (rootProduct h)).natDegree = h.natDegree ∧
    (rootProduct h - X ^ p).natDegree = h.natDegree + 1 := by
  have hm : (rootProduct h).IsMonicOfDegree p := ⟨prod_natDegree h hsum, prod_monic h⟩
  have hne := ne_zero_of_natDegree_gt hpos
  have hid := prod_derivative h hlt
  have hder : derivative (rootProduct h) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hid
    exact (neg_ne_zero.mpr (mul_ne_zero hm.monic.ne_zero hne)) hid.symm
  have hd := congrArg natDegree hid
  rw [natDegree_mul W_ne hder, W_natDegree, natDegree_neg,
    natDegree_mul hm.monic.ne_zero hne, hm.natDegree_eq] at hd
  refine ⟨Nat.add_left_cancel hd, ?_⟩
  have he : derivative (rootProduct h - X ^ p) = derivative (rootProduct h) := by
    rw [derivative_sub, derivative_X_pow, ZMod.natCast_self, C_0, zero_mul, sub_zero]
  rw [degree_of_derivative (hm.natDegree_sub_X_pow hp.out.ne_zero) (by rwa [he]), he,
    Nat.add_left_cancel hd]

end RangeGap
