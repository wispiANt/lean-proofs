module

public import MCycles.Six.CycleWalks
public import MCycles.Six.FiveAux
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The number of 5-cycles of an arbitrary tournament

A closed walk of length 5 in a tournament has no repeated vertex, so `5 c₅ = tr B⁵` for the
adjacency matrix `B`, and `2 B = J - 1 + A`. The trace is expanded with `J W J = (∑ W) J`.
-/

namespace SixGap
open Finset Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The all-ones matrix. -/
def mJ : Matrix V V ℚ := fun _ _ => 1

/-- The sum of all entries. -/
def tot (W : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, W i j

theorem tot_add (W Z : Matrix V V ℚ) : tot (W + Z) = tot W + tot Z := by
  simp [tot, sum_add_distrib]
theorem tot_sub (W Z : Matrix V V ℚ) : tot (W - Z) = tot W - tot Z := by
  simp [tot, sum_sub_distrib]
theorem tot_one : tot (1 : Matrix V V ℚ) = ord V := by
  simp [tot, Matrix.one_apply, ord]
theorem JWJ (W : Matrix V V ℚ) : mJ * (W * mJ) = tot W • mJ := by
  ext i j
  simp only [Matrix.mul_apply, mJ, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul, tot]
theorem JJ : (mJ * mJ : Matrix V V ℚ) = ord V • mJ := by
  ext i j; simp [Matrix.mul_apply, mJ, ord]
theorem trace_WJ (W : Matrix V V ℚ) : (W * mJ).trace = tot W := by
  simp [Matrix.trace, Matrix.mul_apply, mJ, tot]
theorem trace_J : (mJ : Matrix V V ℚ).trace = ord V := by simp [Matrix.trace, mJ, ord]

/-- `tr (J + X)⁵` through the sums of entries of the powers of `X`. -/
theorem trace_five (X : Matrix V V ℚ) :
    ((mJ + X) * ((mJ + X) * ((mJ + X) * ((mJ + X) * (mJ + X))))).trace =
    (X * (X * (X * (X * X)))).trace + 5 * tot (X * (X * (X * X)))
      + 5 * ord V * tot (X * (X * X)) + 5 * tot X * tot (X * X)
      + 5 * ord V ^ 2 * tot (X * X) + 5 * ord V * tot X ^ 2 + 5 * ord V ^ 3 * tot X
      + ord V ^ 5 := by
  have a1 : ∀ Z : Matrix V V ℚ, mJ * (mJ * Z) = ord V • (mJ * Z) := fun Z => by
    rw [← Matrix.mul_assoc, JJ, smul_mul_assoc]
  have b0 := JWJ X
  have b1 : ∀ Z : Matrix V V ℚ, mJ * (X * (mJ * Z)) = tot X • (mJ * Z) := fun Z => by
    rw [← Matrix.mul_assoc X, ← Matrix.mul_assoc mJ, JWJ, smul_mul_assoc]
  have c0 : mJ * (X * (X * mJ)) = tot (X * X) • mJ := by rw [← Matrix.mul_assoc X, JWJ]
  have c1 : ∀ Z : Matrix V V ℚ, mJ * (X * (X * (mJ * Z))) = tot (X * X) • (mJ * Z) := fun Z => by
    have : mJ * (X * (X * (mJ * Z))) = mJ * (X * (X * mJ)) * Z := by simp only [Matrix.mul_assoc]
    rw [this, c0, smul_mul_assoc]
  have d0 : mJ * (X * (X * (X * mJ))) = tot (X * (X * X)) • mJ := by
    rw [← JWJ]; simp only [Matrix.mul_assoc]
  have t : ∀ W : Matrix V V ℚ, (mJ * W).trace = tot W := fun W => by rw [trace_mul_comm, trace_WJ]
  have t1 : ∀ W : Matrix V V ℚ, (X * (mJ * W)).trace = tot (W * X) := fun W => by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_WJ]
  have t2 : ∀ W : Matrix V V ℚ, (X * (X * (mJ * W))).trace = tot (W * (X * X)) := fun W => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_WJ]
  have t3 : ∀ W : Matrix V V ℚ, (X * (X * (X * (mJ * W)))).trace = tot (W * (X * (X * X))) :=
    fun W => by
      have : X * (X * (X * (mJ * W))) = (X * (X * X)) * mJ * W := by simp only [Matrix.mul_assoc]
      rw [this, trace_mul_comm, ← Matrix.mul_assoc, trace_WJ]
  have s1 : (X * mJ).trace = tot X := trace_WJ X
  have s2 : (X * (X * mJ)).trace = tot (X * X) := by rw [← Matrix.mul_assoc, trace_WJ]
  have s3 : (X * (X * (X * mJ))).trace = tot (X * (X * X)) := by
    rw [← trace_WJ]; simp only [Matrix.mul_assoc]
  have s4 : (X * (X * (X * (X * mJ)))).trace = tot (X * (X * (X * X))) := by
    rw [← trace_WJ]; simp only [Matrix.mul_assoc]
  simp only [add_mul, mul_add, trace_add, JJ, a1, b0, b1, c0, c1, d0, mul_smul_comm, trace_smul,
    t, t1, t2, t3, s1, s2, s3, s4, trace_J, smul_eq_mul, Matrix.mul_assoc]
  ring

namespace IsSkew
variable {A : Matrix V V ℚ} (h : IsSkew A)
include h

theorem tot_A : tot A = 0 := h.sum_s
theorem tot_A2 : tot (A * A) = -sg A := by
  rw [← h.sum_t]; simp only [tot, Matrix.mul_apply, rt, rs]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
omit h in
theorem mul_rs (i : V) : ∑ j, (A * A) i j = rt A i := by
  simp only [Matrix.mul_apply, rt, rs]
  rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
theorem A2_symm (i j : V) : (A * A) j i = (A * A) i j := by
  have := h.M_symm i j; rw [mM] at this; simpa using this
theorem tot_A3 : tot (A * (A * A)) = 0 := by
  have : tot (A * (A * A)) = ∑ k, -rs A k * rt A k := by
    simp only [tot, Matrix.mul_apply (M := A) (N := A * A)]
    have : ∀ i, ∑ j, ∑ k, A i k * (A * A) k j = ∑ k, A i k * rt A k := fun i => by
      rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← mul_sum, mul_rs]
    simp only [this]
    rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← sum_mul, h.col]
  rw [this]
  have := h.quad_zero (rs A)
  simp only [neg_mul, sum_neg_distrib]
  rw [neg_eq_zero]; exact this
theorem tot_A4 : tot (A * (A * (A * A))) = tau A := by
  rw [← Matrix.mul_assoc]
  simp only [tot, Matrix.mul_apply (M := A * A) (N := A * A)]
  have : ∀ i, ∑ j, ∑ k, (A * A) i k * (A * A) k j = ∑ k, (A * A) i k * rt A k := fun i => by
    rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← mul_sum, mul_rs]
  simp only [this]
  rw [sum_comm, tau]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, pow_two]
  congr 1
  rw [← mul_rs]; exact sum_congr rfl fun i _ => (h.A2_symm i k).symm

theorem trace_A : A.trace = 0 := by simp [Matrix.trace, h.diag]
theorem trace_A2 : (A * A).trace = -(ord V * (ord V - 1)) := by
  have : (A * A).trace = -(mM A).trace := by rw [mM, trace_neg, neg_neg]
  rw [this]; simp only [Matrix.trace, Matrix.diag, h.M_diag, sum_const, card_univ, nsmul_eq_mul, ord]
theorem trace_A4 : (A * (A * (A * A))).trace = S4 A := by
  rw [← Matrix.mul_assoc]
  have : A * A * (A * A) = mM A * mM A := by rw [mM]; simp
  rw [this]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := mM A), S4]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h.M_symm a b]; ring
theorem trace_A3 : (A * (A * A)).trace = 0 := by
  have e : (A * (A * A)).trace = -(A * (A * A)).trace := by
    conv_lhs => rw [← trace_transpose]
    simp only [transpose_mul, h.tr, neg_mul, mul_neg, neg_neg, trace_neg, Matrix.mul_assoc]
  linarith
theorem trace_A5 : (A * (A * (A * (A * A)))).trace = 0 := by
  have e : (A * (A * (A * (A * A)))).trace = -(A * (A * (A * (A * A)))).trace := by
    conv_lhs => rw [← trace_transpose]
    simp only [transpose_mul, h.tr, neg_mul, mul_neg, neg_neg, trace_neg, Matrix.mul_assoc]
  linarith

/-- The fifth power of `2 B = J - 1 + A`. -/
theorem trace_adj : ((mJ + (A - 1)) * ((mJ + (A - 1)) * ((mJ + (A - 1)) * ((mJ + (A - 1)) *
      (mJ + (A - 1)))))).trace =
    ord V ^ 5 - 5 * ord V ^ 4 + 10 * ord V ^ 3 - 6 * ord V
      - (5 * ord V ^ 2 - 20 * ord V + 30) * sg A - 5 * S4 A + 5 * tau A := by
  rw [trace_five]
  simp only [sub_mul, mul_sub, one_mul, mul_one, tot_sub, trace_sub, h.tot_A, h.tot_A2, h.tot_A3,
    h.tot_A4, tot_one, h.trace_A, h.trace_A2, h.trace_A3, h.trace_A4, h.trace_A5, trace_one]
  simp only [ord]
  ring

end IsSkew

/-- Closed walks of length 5, as a trace. -/
theorem trace_walk (B : Matrix V V ℚ) :
    ∑ x : Fin 5 → V, ∏ i, B (x i) (x (i + 1)) = (B * (B * (B * (B * B)))).trace := by
  have e : ∀ x : Fin 5 → V, ∏ i, B (x i) (x (i + 1)) =
      (fun a b c d p => B a b * B b c * B c d * B d p * B p a) (x 0) (x 1) (x 2) (x 3) (x 4) := by
    intro x; rw [Fin.prod_univ_five]; rfl
  simp only [e]
  have s : ∀ g : V → V → V → V → V → ℚ, ∑ x : Fin 5 → V, g (x 0) (x 1) (x 2) (x 3) (x 4) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, g a b c d p := by
    intro g
    simp only [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type, Fintype.sum_unique]
    rfl
  rw [s fun a b c d p => B a b * B b c * B c d * B d p * B p a]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun p _ => by ring

end

open scoped Classical
variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem closed_five_injective (T : Tournament V) (x : Fin 5 → V)
    (hx : ∀ i, T.arc (x i) (x (i + 1))) : Function.Injective x := by
  have dig : ∀ a b, T.arc a b → ¬ T.arc b a := by
    intro a b h1 h2
    by_cases e : a = b
    · subst e; exact T.irrefl _ h1
    · exact (T.oneArc a b e).mp h1 h2
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  norm_num at h0 h1 h2 h3 h4
  have h4 : T.arc (x 4) (x 0) := h4
  have irr := T.irrefl
  intro i j hij
  by_contra hne
  revert hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | (simp only []; intro e; grind)

theorem count_five (T : Tournament V) : 5 * (T.cycleCount 5 : ℚ) =
    ∑ x : Fin 5 → V, ∏ i, (if T.arc (x i) (x (i + 1)) then (1 : ℚ) else 0) := by
  have h := cycleCount_mul T 4 (by norm_num)
  have h' : ((5 * T.cycleCount 5 : ℕ) : ℚ) = Nat.card (ClosedSeq T 4) := by exact_mod_cast h
  push_cast at h'
  rw [h', ClosedSeq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, true_implies]
  by_cases h1 : ∀ i, T.arc (x i) (x (i + 1))
  · simp [h1, closed_five_injective T x h1]
  · simp [h1]

/-- **The number of 5-cycles of an arbitrary tournament.** -/
theorem five_cycles (T : Tournament V) : 160 * (T.cycleCount 5 : ℚ) =
    ord V ^ 5 - 5 * ord V ^ 4 + 10 * ord V ^ 3 - 6 * ord V
      - (5 * ord V ^ 2 - 20 * ord V + 30) * sg (sgn T) - 5 * S4 (sgn T) + 5 * tau (sgn T) := by
  rw [← (sgn_isSkew T).trace_adj, ← trace_walk]
  have e : ∀ x : Fin 5 → V, ∏ i, (mJ + (sgn T - 1) : Matrix V V ℚ) (x i) (x (i + 1)) =
      32 * ∏ i, (if T.arc (x i) (x (i + 1)) then (1 : ℚ) else 0) := by
    intro x
    have : ∀ a b, (mJ + (sgn T - 1) : Matrix V V ℚ) a b = 2 * (if T.arc a b then (1 : ℚ) else 0) := by
      intro a b; rw [arc_two]
      simp only [mJ, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]; ring
    simp only [this, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]; norm_num
  simp only [e, ← mul_sum, ← count_five]; ring

end SixGap
