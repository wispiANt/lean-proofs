module

public import Mathlib.Tactic.FieldSimp
public import Joined.OverlapBitLaw
public import Joined.OverlapCube

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- The dual of an unnormalized centered bit in the weighted inner product. -/
noncomputable def dualBit (p : ℝ) (x : Bool) : ℝ := centeredBit p x / (p*(1-p))

private theorem bit_reproducing (p : ℝ) (hp : 0 < p) (hp' : p < 1) (x y : Bool) :
    bernoulliWeight p y * (1 + centeredBit p x * dualBit p y) =
      if x = y then 1 else 0 := by
  have hn : 1 - p ≠ 0 := by linarith
  cases x <;> cases y <;> simp [bernoulliWeight, centeredBit, dualBit] <;>
    field_simp [hp.ne', hn] <;> simp

/-- The finite cube expansion in centered monomials, with explicit
coefficients and no normalization by square roots. -/
theorem bit_cube_expansion {n : ℕ} (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), bitMonomial p S x *
      ∑ y : Fin n → Bool, bitCubeWeight p y * f y * ∏ i ∈ S, dualBit p (y i) := by
  classical
  have hdiag (y : Fin n → Bool) :
      bitCubeWeight p y * ∏ i, (1 + centeredBit p (x i) * dualBit p (y i)) =
        if x = y then 1 else 0 := by
    rw [bitCubeWeight, ← prod_mul_distrib]
    simp_rw [bit_reproducing p hp hp']
    by_cases h : x = y
    · subst y
      simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! hxy
        exact h (funext hxy)
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hexpand (y : Fin n → Bool) :
      (∏ i, (1 + centeredBit p (x i) * dualBit p (y i))) =
        ∑ S : Finset (Fin n), bitMonomial p S x * ∏ i ∈ S, dualBit p (y i) := by
    calc
      _ = ∏ i, (centeredBit p (x i) * dualBit p (y i) + 1) := by
        exact prod_congr rfl fun i _ => add_comm _ _
      _ = _ := by
        rw [Fintype.prod_add (fun i => centeredBit p (x i) * dualBit p (y i)) (fun _ => (1 : ℝ))]
        simp [bitMonomial, prod_mul_distrib]
  calc
    _ = ∑ y : Fin n → Bool, (if x = y then 1 else 0) * f y := by
      simp [ite_mul]
    _ = _ := by
      simp_rw [← hdiag, hexpand, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      exact sum_congr rfl fun y _ => by ring

private theorem bit_refresh_mass (p η : ℝ) (x : Bool) :
    (∑ y : Bool, bitRefresh p η x y) = 1 := by
  have hb : (univ : Finset Bool) = {true, false} := by decide
  cases x <;> simp [hb, bitRefresh, bernoulliWeight] <;> ring

private theorem bit_refresh_centered (p η : ℝ) (x : Bool) :
    (∑ y : Bool, bitRefresh p η x y * centeredBit p y) = η * centeredBit p x := by
  have hb : (univ : Finset Bool) = {true, false} := by decide
  cases x <;> simp [hb, bitRefresh, centeredBit, bernoulliWeight] <;> ring

/-- The refresh kernel multiplies a homogeneous monomial by the corresponding
power of its keep probability. -/
theorem bit_cube_refresh_monomial {n : ℕ} (p η : ℝ) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, bitCubeRefresh p η x y * bitMonomial p S y) =
      η^S.card * bitMonomial p S x := by
  let g (i : Fin n) (y : Bool) := bitRefresh p η (x i) y *
    if i ∈ S then centeredBit p y else 1
  have h (y : Fin n → Bool) : bitCubeRefresh p η x y * bitMonomial p S y =
      ∏ i, g i (y i) := by
    unfold bitCubeRefresh bitMonomial g
    rw [prod_mul_distrib, prod_ite_mem_eq]
  simp_rw [h]
  rw [← Fintype.prod_sum g]
  have he (i : Fin n) : (∑ y : Bool, g i y) = if i ∈ S then η * centeredBit p (x i) else 1 := by
    by_cases hi : i ∈ S
    · simpa only [g, ite_eq_left hi] using bit_refresh_centered p η (x i)
    · simpa only [g, ite_eq_right hi, mul_one] using bit_refresh_mass p η (x i)
  simp only [he, prod_ite_mem_eq, prod_mul_distrib, prod_const, bitMonomial]

private theorem joint_conditional_bit_moment (a b t : ℝ) (ha : 0 < a) (ha' : a < 1)
    (x : Bool) (s : Prop) [Decidable s] :
    (∑ y : Bool, jointBitWeight a b t x y * (if s then centeredBit b y else 1)) =
      bernoulliWeight a x * (if s then (t-a*b) / (a*(1-a)) * centeredBit a x else 1) := by
  have hb : (univ : Finset Bool) = {true,false} := by decide
  have hne : 1-a ≠ 0 := by linarith
  by_cases hs : s <;> cases x <;>
    simp [hb, hs, jointBitWeight, centeredBit, bernoulliWeight] <;>
    field_simp [ha.ne', hne] <;> ring

/-- The one-direction bit-field operator on a centered monomial, before
dividing by the first field's marginal weight. -/
theorem joint_bit_conditional_monomial {n : ℕ} (a b t : ℝ) (ha : 0 < a) (ha' : a < 1)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, (∏ i, jointBitWeight a b t (x i) (y i)) * bitMonomial b S y) =
      bitCubeWeight a x * (((t-a*b)/(a*(1-a)))^S.card * bitMonomial a S x) := by
  let g (i : Fin n) (y : Bool) := jointBitWeight a b t (x i) y *
    if i ∈ S then centeredBit b y else 1
  have h (y : Fin n → Bool) :
      (∏ i, jointBitWeight a b t (x i) (y i)) * bitMonomial b S y =
      ∏ i, g i (y i) := by
    unfold bitMonomial g
    rw [prod_mul_distrib, prod_ite_mem_eq]
  simp_rw [h]
  rw [← Fintype.prod_sum g]
  have he (i : Fin n) :
      (∑ y : Bool, g i y) =
        bernoulliWeight a (x i) *
          (if i ∈ S then (t-a*b)/(a*(1-a))*centeredBit a (x i) else 1) :=
    joint_conditional_bit_moment a b t ha ha' (x i) (i ∈ S)
  simp only [he, prod_ite_mem_eq, prod_mul_distrib, prod_const, bitMonomial, bitCubeWeight]

end WindowSlices
