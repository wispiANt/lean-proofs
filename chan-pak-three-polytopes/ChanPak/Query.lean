module

public import ChanPak.QueryTest

import all PaperLib.Computability.CountingComplexity.CountingProblems

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section


open Computability PaperLib.Computability
namespace ChanPak.Counting
open Rank
variable {α Γ : Type} [Finite Γ] {ea : α → List Γ}
variable {H : α → ThreeDMHypergraph} {t i j : α → ℕ}

namespace Rank
omit [Finite Γ] in
theorem modPT (hi : ComputableInPolyTime ea unaryUnit i)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea unaryUnit (fun x => i x % j x) :=
  (polyTime_sub hi (polyTime_mul hj (polyTime_div hi hj))).of_eq fun _ =>
    Nat.mod_eq_sub_mul_div.symm

theorem touchesPT {k : α → ℕ} (hk : ComputableInPolyTime ea unaryUnit k)
    (hr : ComputableInPolyTime ea unaryUnit i) (hs : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x => touches (k x) (i x) (j x)) :=
  ((polyTime_eq hs (modPT (polyTime_div hr (polyTime_mul hk hk)) hk)).or
    (polyTime_eq hs (polyTime_add hk (modPT (polyTime_div hr hk) hk)))).or
    (polyTime_eq hs (polyTime_add (polyTime_mul (computableInPolyTime_const ea unaryUnit 2) hk)
      (modPT hr hk)))

theorem testPT (hH : ComputableInPolyTime ea encodeThreeDMHypergraph H)
    (ht : ComputableInPolyTime ea unaryUnit t) (hi : ComputableInPolyTime ea unaryUnit i)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x => test (H x) (t x) (i x) (j x)) := by
  have hk := queryK hH
  have hv := polyTime_mul (polyTime_mul (computableInPolyTime_const ea unaryUnit 3) hk) ht
  have hn := polyTime_add hv (queryCard hH)
  have a := computableInPolyTime_fst ea unaryUnit
  have b := computableInPolyTime_snd ea unaryUnit
  have r := (bitPT (a.comp hH) b).and
    (polyTime_eq (a.comp hj) (polyTime_add (a.comp hv) (prefixPT (a.comp hH) b)))
  have s := touchesPT (a.comp hk) b (a.comp (polyTime_div hi ht))
  have c := (cubePT hk).exists_lt (r.and s)
  exact ((polyTime_lt hi hn).and (polyTime_lt hj hn)).and
    ((polyTime_eq hi hj).or ((polyTime_lt hi hv).and c))
end Rank

theorem queryFast (hH : ComputableInPolyTime ea encodeThreeDMHypergraph H)
    (ht : ComputableInPolyTime ea unaryUnit t) :
    Fast ea (fun x => queryPresentation (H x) (t x)) := by
  constructor
  · exact polyTime_add (polyTime_mul (polyTime_mul (computableInPolyTime_const ea unaryUnit 3)
      (queryK hH)) ht) (queryCard hH)
  · have a := computableInPolyTime_fst (encodeProdList ea unaryUnit) unaryUnit
    have b := computableInPolyTime_snd (encodeProdList ea unaryUnit) unaryUnit
    have c := a.comp (computableInPolyTime_fst ea unaryUnit)
    have d := a.comp (computableInPolyTime_snd ea unaryUnit)
    exact (testPT (c.comp hH) (c.comp ht) d b).of_eq (fun _ => test_eq _ _ _ _)
end ChanPak.Counting
