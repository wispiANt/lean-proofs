module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- The four atom weights for two bits with the indicated marginals and double mass. -/
def jointBitWeight (a b t : ℝ) : Bool → Bool → ℝ
  | true, true => t
  | true, false => a - t
  | false, true => b - t
  | false, false => 1 - a - b + t

/-- A centered bit without variance normalization. -/
def centeredBit (a : ℝ) (x : Bool) : ℝ := (if x then 1 else 0) - a

/-- A monomial of specified support in the centered bits. -/
def bitMonomial {ι : Type*} (a : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, centeredBit a (x i)

private theorem jointBitMoment (a b t : ℝ) (s u : Prop) [Decidable s] [Decidable u] :
    (∑ x : Bool, ∑ y : Bool, jointBitWeight a b t x y *
      (if s then centeredBit a x else 1) * (if u then centeredBit b y else 1)) =
        if s then (if u then t - a*b else 0) else (if u then 0 else 1) := by
  have hb : (univ : Finset Bool) = {true, false} := by decide
  by_cases hs : s <;> by_cases hu : u <;>
    simp [hs, hu, hb, jointBitWeight, centeredBit] <;> ring

/-- Before thinning, the bilinear form of the two bit fields is diagonal on
centered monomials. Variance normalization converts its diagonal to
powers of the bit correlation. -/
theorem joint_bit_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b t : ℝ) (S T : Finset ι) :
    (∑ x : ι → Bool, ∑ y : ι → Bool, (∏ i, jointBitWeight a b t (x i) (y i)) *
      bitMonomial a S x * bitMonomial b T y) =
        if S = T then (t - a*b)^S.card else 0 := by
  classical
  let weight (i : ι) (x y : Bool) := jointBitWeight a b t x y *
    (if i ∈ S then centeredBit a x else 1) *
    (if i ∈ T then centeredBit b y else 1)
  have hp (x y : ι → Bool) :
      (∏ i, jointBitWeight a b t (x i) (y i)) * bitMonomial a S x * bitMonomial b T y =
        ∏ i, weight i (x i) (y i) := by
    unfold weight bitMonomial
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_mem_eq, prod_ite_mem_eq]
  simp_rw [hp]
  have hs (x : ι → Bool) : (∑ y : ι → Bool, ∏ i, weight i (x i) (y i)) =
      ∏ i, ∑ y : Bool, weight i (x i) y :=
    (Fintype.prod_sum (fun i y => weight i (x i) y)).symm
  simp_rw [hs]
  rw [← Fintype.prod_sum (fun i (x : Bool) => ∑ y : Bool, weight i x y)]
  change (∏ i, ∑ x : Bool, ∑ y : Bool, jointBitWeight a b t x y *
    (if i ∈ S then centeredBit a x else 1) *
    (if i ∈ T then centeredBit b y else 1)) = _
  simp_rw [jointBitMoment]
  split_ifs with h
  · subst T
    calc
      _ = ∏ i, if i ∈ S then t-a*b else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [hi]
      _ = _ := by rw [prod_ite_mem_eq, prod_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! hh
      exact h (Finset.ext hh)
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

/-- Differentiating the bit-field bilinear form at the disjoint law. Its
diagonal is the formal derivative of the corresponding correlation power. -/
theorem hasDerivAt_joint_bit_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (S T : Finset ι) :
    HasDerivAt (fun t => ∑ x : ι → Bool, ∑ y : ι → Bool,
      (∏ i, jointBitWeight a b t (x i) (y i)) * bitMonomial a S x * bitMonomial b T y)
      (if S = T then (S.card : ℝ) * (-(a*b))^(S.card - 1) else 0) 0 := by
  simp_rw [joint_bit_monomial]
  by_cases h : S = T
  · subst T
    simp only [ite_true]
    have hbase : HasDerivAt (fun t : ℝ => t-a*b) 1 0 :=
      HasDerivAt.sub_const _ (hasDerivAt_id _)
    simpa using hbase.fun_pow S.card
  · simp only [h, ite_false]
    exact hasDerivAt_const 0 0

end WindowSlices
