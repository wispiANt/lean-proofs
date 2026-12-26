module

public import ChanPak.Emit

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section


/-! Compiling fixed-width row templates into polynomial-time bit strings.
The alphabet encoder is arbitrary. Each row body selects one of four
constant strings according to the two column-equality tests. -/
open Computability PaperLib.Computability
namespace ChanPak.Wire
variable {α Γ : Type} [Finite Γ] {ea : α → List Γ}

private theorem lookupTime (g : Bool → Bool → List Bool) {a b : α → Bool}
    (ha : ComputableInPolyTime ea encodeBool a) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x => g (a x) (b x)) := by
  have c (i j : Bool) := computableInPolyTime_const ea id (g i j)
  refine (ha.ite (hb.ite (c true true) (c true false))
    (hb.ite (c false true) (c false false))).of_eq ?_
  intro x
  cases a x <;> cases b x <;> rfl

theorem lineTime (c : Dst → List Bool) (k : Kind) {n a b : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (ha : ComputableInPolyTime ea unaryUnit a)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea id (fun x => line c (n x) k (a x) (b x)) := by
  have x := computableInPolyTime_fst ea unaryUnit
  have j := computableInPolyTime_snd ea unaryUnit
  have col := lookupTime (fun s t => c (emit (.inr (k,s,t))))
    (polyTime_eq (x.comp ha) j) (polyTime_eq (x.comp hb) j)
  exact polyTime_list_append (computableInPolyTime_const ea id (c (emit (.inl k))))
    (hn.build_flatMap_bool col)

theorem sideTime (c : Dst → List Bool) (k l t : Kind) {m o : α → ℕ}
    {T : α → Type} [∀ x, PartialOrder (T x)] {F : ∀ x, Presentation (T x)}
    (hm : ComputableInPolyTime ea unaryUnit m)
    (ho : ComputableInPolyTime ea unaryUnit o) (hF : Fast ea F) :
    ComputableInPolyTime ea id (fun x => side c (m x) (o x) k l t (F x).rel) := by
  have n := polyTime_mul (computableInPolyTime_const ea unaryUnit 2) hm
  have r := polyTime_sub hm (computableInPolyTime_const ea unaryUnit 1)
  let e := encodeProdList ea unaryUnit
  have x := computableInPolyTime_fst ea unaryUnit
  have i := computableInPolyTime_snd ea unaryUnit
  have xi := computableInPolyTime_fst e unaryUnit
  have j := computableInPolyTime_snd e unaryUnit
  have oi := polyTime_add (x.comp ho) i
  have oj := polyTime_add (xi.comp (x.comp ho)) j
  have i1 := polyTime_add i (computableInPolyTime_const e unaryUnit 1)
  have j1 := polyTime_add j (computableInPolyTime_const _ unaryUnit 1)
  have check1 := (((x.prodMk (computableInPolyTime_const e unaryUnit 0)).prodMk i1).comp hF.cmp)
  have check2 := (((xi.comp (x.prodMk i1)).prodMk j1).comp hF.cmp)
  have a := lineTime c k (x.comp n) oi (x.comp n)
  have b := check1.ite (lineTime c l (x.comp n) (x.comp r) oi)
    (computableInPolyTime_const e id ([] : List Bool))
  have d := check2.ite (lineTime c t (xi.comp (x.comp n)) (xi.comp oi) oj)
    (computableInPolyTime_const _ id ([] : List Bool))
  exact polyTime_list_append (r.build_flatMap_bool a) (polyTime_list_append
    (r.build_flatMap_bool b) (r.build_flatMap_bool ((x.comp r).build_flatMap_bool d)))

end ChanPak.Wire
