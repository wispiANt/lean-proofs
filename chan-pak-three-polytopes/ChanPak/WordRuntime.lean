module

public import ChanPak.ComparatorBasic
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
public import PaperLib.Computability.Complexity.PolynomialTime.Combinators

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-! Compute both components of a word ratio, reading its bits from right to left.
Each step at most doubles the larger component. -/
open Computability PaperLib.Computability Polynomial
namespace ChanPak
namespace WordCalc

def pair : List Bool → ℕ × ℕ
  | [] => (1,1)
  | x::xs => let p := pair xs
             (p.1 + p.2, if x then p.1 else p.2)

theorem spec (l : List Bool) :
    0 < (pair l).1 ∧ 0 < (pair l).2 ∧
    ratio (word l) = ((pair l).1 : ℚ) / (pair l).2 := by
  induction l with
  | nil => simp [pair,word,unitMark_ratio]
  | cons x l ih =>
    obtain ⟨ha,hb,he⟩ := ih
    cases x
    · simp only [pair, word, Step.ratio_keep, he, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega,hb,?_⟩
      rw [Nat.cast_add,add_div,div_self (by positivity),add_comm]
    · simp only [pair, word, Step.ratio_switch, he, ↓reduceIte, inv_div]
      refine ⟨by omega,ha,?_⟩
      rw [Nat.cast_add,add_div,div_self (by positivity)]

theorem bound (l : List Bool) :
    (pair l).1 ≤ 2^l.length ∧ (pair l).2 ≤ 2^l.length := by
  induction l with
  | nil => simp [pair]
  | cons b l ih => cases b <;> simp [pair, pow_succ] <;> omega

def step (p : (List Bool × ℕ) × List ℕ) : List ℕ :=
  let a := p.2.headD 0
  let b := p.2.getD 1 0
  [a+b, if p.1.1.getD (p.1.1.length - p.1.2 - 1) false then a else b]

def code (l : List Bool) := [(pair l).1, (pair l).2]

theorem run (l : List Bool) (j : ℕ) (hj : j ≤ l.length) :
    iterNatList step (fun _ => [1,1]) l j = code (l.drop (l.length-j)) := by
  induction j with
  | zero => simp [iterNatList_zero, code, pair]
  | succ j ih =>
    rw [iterNatList_succ, ih (by omega), Nat.sub_succ, Nat.pred_eq_sub_one,
      List.drop_eq_getElem_cons (show l.length - j - 1 < l.length by omega),
      show l.length-j-1+1 = l.length-j by omega]
    unfold step
    dsimp only
    rw [List.getD_eq_getElem l false (by omega)]
    rfl

local notation "raw" => (id : List Bool → List Bool)
local notation "state" => encodeProdList (encodeProdList raw unaryUnit) encodeBinaryNatList

theorem stepTime : ComputableInPolyTime state encodeBinaryNatList step := by
  have hi := computableInPolyTime_fst (encodeProdList raw unaryUnit) encodeBinaryNatList
  have hl := hi.comp (computableInPolyTime_fst raw unaryUnit)
  have hj := hi.comp (computableInPolyTime_snd raw unaryUnit)
  have hs := computableInPolyTime_snd (encodeProdList raw unaryUnit) encodeBinaryNatList
  have ha := hs.comp computableInPolyTime_headD_binNatList
  have one := computableInPolyTime_const state unaryUnit 1
  have hb := (hs.prodMk one).comp computableInPolyTime_getD_binNatList
  have hbit := polyTime_list_getD hl
    (polyTime_sub (polyTime_sub (hl.comp (computableInPolyTime_length raw)) hj) one)
  exact (((ha.prodMk hb).comp computableInPolyTime_add_nat_binary).prodMk
    ((hbit.ite ha hb).comp computableInPolyTime_singleton_binNatList)).comp
    computableInPolyTime_cons_binNatList

theorem codeTime : ComputableInPolyTime raw encodeBinaryNatList code := by
  have hlen : ComputableInPolyTime raw unaryUnit List.length := computableInPolyTime_length raw
  have hinit := computableInPolyTime_const raw encodeBinaryNatList [1,1]
  refine (computableInPolyTime_iterate_natList hlen hinit stepTime
    (C 2 * (C 2 * (X+1) + C 2)) ?_).of_eq ?_
  swap
  · intro l
    rw [run _ _ le_rfl, Nat.sub_self, List.drop_zero]
  · intro l j hj
    rw [run l j hj]
    let w := l.drop (l.length - j)
    have hle : 2^w.length ≤ (2 : ℕ)^l.length :=
      Nat.pow_le_pow_right (by decide) (by simp [w])
    have hc : ∀ x ∈ code w, x ≤ 2^l.length := by
      intro x hx
      simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact (bound w).1.trans hle
      · exact (bound w).2.trans hle
    refine (length_encodeBinaryNatList_le_of_forall_le _ _ hc).trans ?_
    have hb := length_encodeBinaryNat_le_of_lt_two_pow (2^l.length) (l.length+1)
      (by rw [pow_succ]; have := Nat.one_le_pow l.length 2 (by decide); omega)
    simp [code]
    omega
end WordCalc

theorem wordTime : ∃ a b : List Bool → ℕ, ComputableInPolyTime id encodeBinaryNat a ∧
    ComputableInPolyTime id encodeBinaryNat b ∧ ∀ l, 0 < a l ∧ 0 < b l ∧
      ratio (word l) = (a l : ℚ) / b l :=
  ⟨fun l => (WordCalc.pair l).1, fun l => (WordCalc.pair l).2,
    WordCalc.codeTime.comp computableInPolyTime_headD_binNatList,
    (WordCalc.codeTime.prodMk (computableInPolyTime_const id unaryUnit 1)).comp
      computableInPolyTime_getD_binNatList,
    WordCalc.spec⟩

end ChanPak
