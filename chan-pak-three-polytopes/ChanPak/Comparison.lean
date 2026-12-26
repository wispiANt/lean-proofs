module

public import ChanPak.Query
public import ChanPak.EasyLE
public import ChanPak.CountingSharp

import all PaperLib.Computability.CountingComplexity.CountingProblems

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-!
For each 3DM instance guess the list of all query counts at once. Check
every entry with a bounded universal quantifier. On the resulting subtype
the interpolant is known to be the natural #3DM count, including when k>n.
-/
open Computability PaperLib.Computability Order
noncomputable section
namespace ChanPak.Counting

def EasyRecovery := ∀ {α Γ : Type} [Finite Γ] {ea : α → List Γ} {k n : α → ℕ}
    {L : α → List ℕ} {f : α → ℕ},
    ComputableInPolyTime ea unaryUnit k → ComputableInPolyTime ea unaryUnit n →
    ComputableInPolyTime ea encodeBinaryNatList L →
    (∀ x, recover (k x) (n x) (fun i => (L x)[i]?.getD 0) = (f x : ℚ)) →
    ComputableInPolyTime ea encodeBinaryNat f

namespace Compare
def lengthQ (H : ThreeDMHypergraph) := (3*H.k+1)*H.edges.card+1
def height (H : ThreeDMHypergraph) := 1 + H.edges.card + 3*H.k*lengthQ H
def limit (H : ThreeDMHypergraph) := lengthQ H * (2*(height H * height H) + 2)
def valid (H : ThreeDMHypergraph) (L : List ℕ) :=
  ∀ i < lengthQ H, L[i]?.getD 0 = linearExtensionCount (Query H i)

theorem witness (H : ThreeDMHypergraph) :
    ∃ L, (encodeBinaryNatList L).length ≤ limit H ∧ valid H L := by
  let L := (List.range (lengthQ H)).map (fun i => linearExtensionCount (Query H i))
  refine ⟨L, ?_, fun i hi => by simp only [L,List.getElem?_map,List.getElem?_range hi]; rfl⟩
  have hc : ∀ x ∈ L, x ≤ (height H).factorial := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    refine (linearExtensionCount_le_factorial _).trans (Nat.factorial_le ?_)
    rw [Nat.card_eq_fintype_card,query_card]
    exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_left _ (List.mem_range.mp hi).le)
  have hb : (encodeBinaryNat (height H).factorial).length ≤ height H * height H := by
    apply length_encodeBinaryNat_le_of_lt_two_pow
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans_lt
      (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by unfold height; omega))
  refine (length_encodeBinaryNatList_le_of_forall_le _ _ hc).trans ?_
  rw [show L.length = lengthQ H by simp [L]]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)

variable {α Γ : Type} [Finite Γ] {ea : α → List Γ} {H : α → ThreeDMHypergraph}

theorem lengthPT (h : ComputableInPolyTime ea encodeThreeDMHypergraph H) :
    ComputableInPolyTime ea unaryUnit (fun x => lengthQ (H x)) := by
  have c := computableInPolyTime_const ea unaryUnit
  exact polyTime_add (polyTime_mul (polyTime_add (polyTime_mul (c 3) (queryK h)) (c 1))
    (queryCard h)) (c 1)

theorem limitPT (h : ComputableInPolyTime ea encodeThreeDMHypergraph H) :
    ComputableInPolyTime ea unaryUnit (fun x => limit (H x)) := by
  have c := computableInPolyTime_const ea unaryUnit
  have l := lengthPT h
  have v := polyTime_add (polyTime_add (c 1) (queryCard h))
    (polyTime_mul (polyTime_mul (c 3) (queryK h)) l)
  exact polyTime_mul l (polyTime_add (polyTime_mul (c 2) (polyTime_mul v v)) (c 2))

theorem validPH (le : EasyLE) (h : ComputableInPolyTime ea encodeThreeDMHypergraph H)
    {L : α → List ℕ} (hl : ComputableInPolyTime ea encodeBinaryNatList L) :
    PH ea (fun x => valid (H x) (L x)) := by
  let p := fun x : α × ℕ => x.2 < lengthQ (H x.1)
  have val : ComputableInPolyTime (encodeProdList ea unaryUnit ∘ Subtype.val (p := p))
      (encodeProdList ea unaryUnit) Subtype.val :=
    .reencode (computableInPolyTime_id id) (fun _ => rfl)
  have a := val.comp (computableInPolyTime_fst ea unaryUnit)
  have i := val.comp (computableInPolyTime_snd ea unaryUnit)
  have v := ((a.comp hl).prodMk i).comp computableInPolyTime_getD_binNatList
  exact PH.all (lengthPT h) (R := fun x j => (L x)[j]?.getD 0 =
      linearExtensionCount (Query (H x) j))
    (le (queryFast (a.comp h) i) (fun _ => querySorted _ _)
      (v.of_eq (g := fun x : Subtype p => (L x.val.1)[x.val.2]?.getD 0) (fun _ => List.getD_eq_getElem?_getD)))

theorem withCount (le : EasyLE) (recov : EasyRecovery)
    (h : ComputableInPolyTime ea encodeThreeDMHypergraph H) {q : α → Prop}
    (step : ∀ {β Δ : Type} [Finite Δ] {eb : β → List Δ} {π : β → α},
      ComputableInPolyTime eb ea π →
      ComputableInPolyTime eb encodeBinaryNat (fun x => countThreeDM (H (π x))) →
      PH eb (fun x => q (π x))) : PH ea q := by
  let ver := fun x : α × List ℕ => valid (H x.1) x.2
  let enc := encodeProdList ea encodeBinaryNatList
  have a := computableInPolyTime_fst ea encodeBinaryNatList
  have b := computableInPolyTime_snd ea encodeBinaryNatList
  have check : PH enc ver := validPH le (a.comp h) b
  have val : ComputableInPolyTime (enc ∘ Subtype.val (p := ver)) enc Subtype.val :=
    .reencode (computableInPolyTime_id id) (fun _ => rfl)
  have π := val.comp a
  have hh := π.comp h
  have hc : ComputableInPolyTime (enc ∘ Subtype.val (p := ver)) encodeBinaryNat
      (fun x => countThreeDM (H x.val.1)) := by
    apply recov (queryK hh) (queryCard hh) (val.comp b)
    intro x
    apply recover_threeDM
    exact fun i hi => x.property i (Nat.lt_succ_of_le hi)
  refine PH.guess computableInPolyTime_decodeBinaryNatList decodeBinaryNatList_encodeBinaryNatList
    (limitPT h) (R := fun x l => valid (H x) l ∧ q x)
    (check.guard (q := fun x => q x.1) (step π hc)) (fun _ _ hx => hx.2) ?_
  intro x hx
  obtain ⟨L,hl,hv⟩ := witness (H x)
  exact ⟨L,hl,hv,hx⟩

end Compare

open Compare in
theorem comparisonPH (le : EasyLE) (recov : EasyRecovery) :
    PH (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph)
      (fun x => countThreeDM x.2 ≤ countThreeDM x.1) := by
  have a := computableInPolyTime_fst encodeThreeDMHypergraph encodeThreeDMHypergraph
  have b := computableInPolyTime_snd encodeThreeDMHypergraph encodeThreeDMHypergraph
  apply withCount le recov a
  intro β Δ _ eb π hp h1
  apply withCount le recov (hp.comp b)
  intro γ Θ _ ec ρ hr h2
  exact PH.test ((h2.prodMk (hr.comp h1)).comp computableInPolyTime_le_binNat)
    (fun _ => decide_eq_true_iff.symm)

end ChanPak.Counting
