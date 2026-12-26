module

public import ChanPak.CountingRuntimeFormula

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-! The rational recovery stage of the incidence-poset reduction, including exact
conversion back to binary naturals when the supplied data give a natural result. -/
open Computability PaperLib.Computability Polynomial
namespace ChanPak.Counting
open ChanPak.Counting.Runtime
variable {α Γ : Type} [Finite Γ] {ea : α → List Γ}
variable {k n : α → ℕ} {L : α → List ℕ}

theorem recover_rat_poly (hk : ComputableInPolyTime ea unaryUnit k)
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hL : ComputableInPolyTime ea encodeBinaryNatList L) :
    QR ea (fun x => recover (k x) (n x) (fun i => (L x)[i]?.getD 0)) := by
  have hb := polyTime_mul (lit 3) hk
  have hm := polyTime_add (polyTime_mul (polyTime_add hb (lit 1)) hn) (lit 1)
  have hget := (((computableInPolyTime_fst ea unaryUnit).comp hL).prodMk idx).comp
    computableInPolyTime_getD_binNatList
  have hs := QR.sum hm (((denVal (up hb) (up hn) idx).mul
    ((QR.binary hget).div (factorial (polyTime_add (up hn) (polyTime_mul (up hb) idx))))).mul
    (basisVal (up hm) idx))
  refine (QR.branch (polyTime_le hk hn) (hs.div (scaleVal hk hn)) (QR.const 0)).congr fun x => ?_
  simp only [recover, decide_eq_true_eq, Lagrange.interpolate_apply, eval_finsetSum, eval_mul,
    eval_C, Function.comp_apply, List.getD_eq_getElem?_getD]

theorem recover_poly {f : α → ℕ} (hk : ComputableInPolyTime ea unaryUnit k)
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hL : ComputableInPolyTime ea encodeBinaryNatList L)
    (hf : ∀ x, recover (k x) (n x) (fun i => (L x)[i]?.getD 0) = (f x : ℚ)) :
    ComputableInPolyTime ea encodeBinaryNat f :=
  (recover_rat_poly hk hn hL).natResult hf

theorem recover_threeDM_poly {H : α → ThreeDMHypergraph}
    (hk : ComputableInPolyTime ea unaryUnit (fun x => (H x).k))
    (hn : ComputableInPolyTime ea unaryUnit (fun x => (H x).edges.card))
    (hL : ComputableInPolyTime ea encodeBinaryNatList L)
    (hgood : ∀ x, ∀ i ≤ (3*(H x).k+1)*(H x).edges.card,
      (L x)[i]?.getD 0 = Order.linearExtensionCount (Query (H x) i)) :
    ComputableInPolyTime ea encodeBinaryNat (fun x => countThreeDM (H x)) :=
  recover_poly hk hn hL fun x => recover_threeDM (H x) _ (hgood x)

end ChanPak.Counting
