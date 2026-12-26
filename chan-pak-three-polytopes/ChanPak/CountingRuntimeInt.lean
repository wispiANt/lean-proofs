module

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

public import ChanPak.Interfaces
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
public import PaperLib.Computability.Complexity.PolynomialTime.Combinators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import all PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

@[expose] public section


/-! Polynomial-time bounded products of binary integers, via a signed accumulator. -/
open Computability PaperLib.Computability Polynomial
namespace ChanPak.Counting.Runtime
variable {α Γ : Type} {ea : α → List Γ} [Finite Γ]
local notation "PT" => ComputableInPolyTime

omit [Finite Γ] in
theorem intSum {n : α → ℕ} {f : α × ℕ → ℤ}
    (hn : PT ea unaryUnit n) (hf : PT (encodeProdList ea unaryUnit) encodeSignedBinaryInt f) :
    PT ea encodeSignedBinaryInt (fun x => ∑ i ∈ Finset.range (n x), f (x,i)) := by
  have hp := (computableInPolyTime_sum_range_binNat hn
    (hf.comp computableInPolyTime_toNat_int)).comp computableInPolyTime_natCast_int
  have hm := (computableInPolyTime_sum_range_binNat hn
    ((hf.comp computableInPolyTime_neg_int).comp computableInPolyTime_toNat_int)).comp
    computableInPolyTime_natCast_int
  refine ((hp.prodMk hm).comp computableInPolyTime_sub_int).of_eq fun x => ?_
  simp only [Function.comp_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  omega

private def step (f : α × ℕ → ℤ) (s : (α × ℕ) × List ℕ) : List ℕ :=
  [intToNatCode (natCodeToInt (s.2.headD 0) * f s.1)]

private theorem step_poly {f : α × ℕ → ℤ}
    (hf : PT (encodeProdList ea unaryUnit) encodeSignedBinaryInt f) :
    PT (encodeProdList (encodeProdList ea unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList (step f) := by
  have hp := (computableInPolyTime_fst _ encodeBinaryNatList).comp hf
  have hq := ((computableInPolyTime_snd (encodeProdList ea unaryUnit) encodeBinaryNatList).comp
    computableInPolyTime_headD_binNatList).comp computableInPolyTime_natCodeToInt
  exact (((hq.prodMk hp).comp computableInPolyTime_mul_int).comp
    computableInPolyTime_intToNatCode).comp computableInPolyTime_singleton_binNatList

private theorem step_run (f : α × ℕ → ℤ) (x : α) (j : ℕ) :
    iterNatList (step f) (fun _ => [intToNatCode 1]) x j =
      [intToNatCode (∏ i ∈ Finset.range j, f (x,i))] := by
  induction j with
  | zero => simp [iterNatList_zero]
  | succ j ih => simp [iterNatList_succ, ih, step, natCodeToInt_intToNatCode, Finset.prod_range_succ]

private theorem bit_bound (z : ℤ) (m : ℕ) (hm : z.natAbs ≤ 2 ^ m) :
    (encodeBinaryNatList [intToNatCode z]).length ≤ 2 * (m+2) + 2 := by
  have h := length_encodeBinaryNatList_le_of_forall_le [intToNatCode z] (intToNatCode z)
    (by simp)
  have hb : intToNatCode z < 2 ^ (m+2) := by
    have := intToNatCode_le z
    have := Nat.one_le_pow m 2 (by decide)
    rw [pow_add]
    omega
  have hl := length_encodeBinaryNat_le_of_lt_two_pow _ _ hb
  simp only [List.length_cons, List.length_nil, zero_add, one_mul] at h
  omega

theorem intProd {n : α → ℕ} {f : α × ℕ → ℤ}
    (hn : PT ea unaryUnit n) (hf : PT (encodeProdList ea unaryUnit) encodeSignedBinaryInt f) :
    PT ea encodeSignedBinaryInt (fun x => ∏ i ∈ Finset.range (n x), f (x,i)) := by
  obtain ⟨A,hA⟩ := hn.exists_output_length_poly
  obtain ⟨B,hB⟩ := (computableInPolyTime_build_binNatList hn
    (hf.comp computableInPolyTime_natAbs_int)).exists_output_length_poly
  have he : PT ea encodeBinaryNatList
      (fun x => iterNatList (step f) (fun _ => [intToNatCode 1]) x (n x)) := by
    apply computableInPolyTime_iterate_natList hn
      (computableInPolyTime_const _ _ _) (step_poly hf) (C 2 * (B*A + C 2) + C 2)
    intro x j hj
    rw [step_run, eval_add, eval_mul, eval_add, eval_mul, eval_C]
    apply bit_bound
    have hAx := hA x
    simp only [unaryUnit, List.length_replicate] at hAx
    let l := (List.range (n x)).map (fun i => (f (x,i)).natAbs)
    have hl := (sum_lt_two_pow_length_encodeBinaryNatList l).le.trans
      (Nat.pow_le_pow_right (by decide) (hB x))
    rw [Int.natAbs_prod]
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (hj.trans hAx)))
    rw [pow_mul]
    have hm : ∀ i ∈ Finset.range j, (f (x,i)).natAbs ≤ 2 ^ B.eval (ea x).length := by
      intro i hi
      have hmem : (f (x,i)).natAbs ∈ l :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hj), rfl⟩
      exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem).trans hl
    simpa using Finset.prod_le_prod hm
  refine ((he.comp computableInPolyTime_headD_binNatList).comp
    computableInPolyTime_natCodeToInt).of_eq fun x => ?_
  simp [step_run, natCodeToInt_intToNatCode]
end ChanPak.Counting.Runtime
