module

public import EH26.GeoBit

/-!
Eliminate the optimization theorem's upper comparison hypothesis in
favor of finite product witnesses for each strict size and cost target.
-/

@[expose] public section
namespace EH26.Geo
open EH25.Opt EH25.Opt.Log

/-- A construction task about individual rational instances of a marked
family. There are no cuts or extremal counts in this hypothesis. -/
def TraceProducts (marked : Family → Prop) :=
  ∀ k, 8 ≤ k → ∀ a ∈ Family.all k, marked a → ∀ p, a.menu.Domain p →
    ∀ L U : Rat, 0 < L → 0 < U → (a.menu.exactS p).Lower L →
      (a.menu.exactN p).Upper U → Traces L U

private theorem choose_step {x z w : Rat} (px : 0 < x) (pz : 0 < z) (lt : z < w) :
    ∃ e : Rat, 0 < e ∧ ∀ u, x ≤ u → z*(u+2*e)^2 < w*u^2 := by
  have step := Rat.mul_pos (show 0 < w-z by grind) px
  have h := Rat.mul_pos (show (0:Rat) < 6 by decide) pz
  let y := ((w-z)*x)/(6*z)
  have py : 0 < y := (Rat.lt_div_iff h).mpr (by grind)
  let A := if x < y then x else y
  have b : 0 < A ∧ A ≤ x ∧ A ≤ y := by unfold A; split <;> grind
  let e := A/3
  have eq : e*3 = A := Rat.div_mul_cancel (by decide)
  have pe : 0 < e := by grind
  have small : e < y := by grind
  have cost := (Rat.lt_div_iff h).mp small
  refine ⟨e,pe,?_⟩
  intro u hu
  have pu : 0 < u := by grind
  have lim := Rat.mul_nonneg (show 0 ≤ w-z by grind) (show 0 ≤ u-x by grind)
  have v := Rat.mul_pos pu (show 0 < (w-z)*u-6*z*e by grind)
  have r := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos pz pe)) (show 0 ≤ u-2*e by grind)
  simp only [Rat.pow_succ,Rat.pow_zero]
  grind

theorem strict_product {S N : Bit} {f g : Seq} (hs : S.Match f) (hn : N.Match g)
    (build : ∀ L U : Rat, 0 < L → 0 < U → S.Lower L → N.Upper U → Traces L U)
    {z : Rat} (hz : tests.belowSup z) (pz : 0 < z) :
    S.p = 1 ∨ ∃ s : Rat, 0 < s ∧ S.Upper s ∧ N.Lower (z*s^2) := by
  by_cases ne : S.p = 1
  · exact .inl ne
  obtain ⟨v,zv,cof⟩ := hz
  let w := (z+v)/2
  have e : w*2 = z+v := Rat.div_mul_cancel (by decide)
  have zw : z < w := by grind
  have hw : tests.belowSup w := ⟨v,by grind,cof⟩
  obtain ⟨x,px,l⟩ := Interval.lower_positive hs ne
  obtain ⟨δ,pδ,st⟩ := choose_step px pz zw
  obtain ⟨u,xu,lo,hi⟩ := Interval.straddle hs l px pδ
  let s := u+2*δ
  have pu : 0 < u := by grind
  have ps : 0 < s := by unfold s; grind
  have gap : z*s^2 < w*u^2 := st u xu
  have pos := Rat.mul_pos pz (Rat.pow_pos (n:=2) ps)
  let U := (z*s^2+w*u^2)/2
  have ue : U*2 = z*s^2+w*u^2 := Rat.div_mul_cancel (by decide)
  have step : z*s^2 < U := by grind
  refine .inr ⟨s,ps,hi,?_⟩
  rcases Interval.located hn (Rat.le_of_lt pos) step with a|a
  · exact a
  · have bad := interpolate pu (show 0 < U by grind) (build u U pu (by grind) lo a) hw
    grind

theorem trace_product {marked : Family → Prop} (h : TraceProducts marked) :
    EH25.Opt.Product marked tests := by
  intro k hk a ha hm p hp z hz pz
  obtain ⟨s,n⟩ := Menu.exact_match (a.regular ha) hp
  exact strict_product s n (h k hk a ha hm p hp) hz pz

end EH26.Geo
