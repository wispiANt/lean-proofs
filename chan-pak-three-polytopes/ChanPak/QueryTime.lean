module

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

public import ChanPak.QueryRank

import all PaperLib.Computability.CountingComplexity.CountingProblems

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section


open Computability PaperLib.Computability
namespace ChanPak.Counting
open Rank
variable {α Γ : Type} [Finite Γ] {ea : α → List Γ} {H : α → ThreeDMHypergraph}

theorem queryK (hH : ComputableInPolyTime ea encodeThreeDMHypergraph H) :
    ComputableInPolyTime ea unaryUnit (fun x => (H x).k) := by
  have len := hH.comp (computableInPolyTime_length encodeThreeDMHypergraph)
  have i := computableInPolyTime_snd ea unaryUnit
  have hw := polyTime_add (polyTime_add i (computableInPolyTime_const _ unaryUnit 1))
      (polyTime_mul (polyTime_mul i i) i)
  refine (len.count_lt (polyTime_lt hw ((computableInPolyTime_fst ea unaryUnit).comp len))).of_eq ?_
  intro x
  change ((List.range (encodeThreeDMHypergraph (H x)).length).filter
    (fun j => decide (width j < (encodeThreeDMHypergraph (H x)).length))).length = _
  have h : (encodeThreeDMHypergraph (H x)).length = width (H x).k := by
    simp [encodeThreeDMHypergraph,encodeUnaryToken,width,cube]; omega
  rw [h,← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
    List.toFinset_range, ← Finset.card_range (H x).k]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range,decide_eq_true_eq,width_strict.lt_iff_lt,Finset.card_range]
  unfold width; omega

namespace Rank
omit [Finite Γ] in
theorem cubePT {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x => cube (f x)) :=
  polyTime_mul (polyTime_mul hf hf) hf

theorem bitPT (hH : ComputableInPolyTime ea encodeThreeDMHypergraph H)
    {i : α → ℕ} (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x => bit (H x) (i x)) := by
  have raw : ComputableInPolyTime encodeThreeDMHypergraph id encodeThreeDMHypergraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
  exact polyTime_list_getD (hH.comp raw)
    (polyTime_add (polyTime_add (queryK hH) (computableInPolyTime_const ea unaryUnit 1)) hi)

def prefixCount (H : ThreeDMHypergraph) (i : ℕ) :=
  ((List.range i).filter (bit H)).length

theorem prefixPT (hH : ComputableInPolyTime ea encodeThreeDMHypergraph H)
    {i : α → ℕ} (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea unaryUnit (fun x => prefixCount (H x) (i x)) :=
  hi.count_lt (bitPT ((computableInPolyTime_fst ea unaryUnit).comp hH)
    (computableInPolyTime_snd ea unaryUnit))
end Rank

theorem queryCard (hH : ComputableInPolyTime ea encodeThreeDMHypergraph H) :
    ComputableInPolyTime ea unaryUnit (fun x => (H x).edges.card) :=
  (prefixPT hH (cubePT (queryK hH))).of_eq fun x =>
    (before_count (H x) _ le_rfl).trans (last _)

end ChanPak.Counting
