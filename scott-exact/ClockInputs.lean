module

public import ClockStrip

@[expose] public section

/-! Build the strip inputs from the two branch choices and enclosures
of elementary logarithms. Use the distance to 1/2 to bound the quadratic
without losing first-order accuracy near its maximum. -/
open Set Real
namespace TwoColours.Cells

namespace Span
def quad (a : Span) (left : Bool) :=
  let d := if left then (nat 1).sub ((nat 2).mul a) else ((nat 2).mul a).sub (nat 1)
  (nat 1).sub (d.mul d)

lemma Has.quad {a : Span} {v : ℝ} (h : a.Has v) (hv : v ≤ 1) (side : Bool)
    (hs : if side then v ≤ 1/2 else 1/2 ≤ v) : (a.quad side).Has (4*v*(1-v)) := by
  have := h.nn
  cases side <;> simp only [Span.quad,Bool.false_eq_true,ite_false,ite_true] at hs ⊢
  · have d := (two.mul h).sub one (by linarith)
    rw [show 4*v*(1-v) = 1-(2*v-1)*(2*v-1) by ring]
    exact one.sub (d.mul d) (by nlinarith)
  · have d := one.sub (two.mul h) (by linarith)
    rw [show 4*v*(1-v) = 1-(1-2*v)*(1-2*v) by ring]
    exact one.sub (d.mul d) (by nlinarith)
end Span

structure StripData where
  v : Span
  n : Span
  E : Span
  L : Span
  c : Span
  lam : Span
  left : Bool
  tangent : Bool
  logE : Diff
  logQ : Diff
  logV : Diff
  logB : Diff

namespace StripData
def rank (d : StripData) := d.n.add (Span.nat 1)
def slope (d : StripData) :=
  (d.rank.mul (((Span.nat 2).mul d.E).sub (Span.nat 1))).div ((Span.nat 1).sub d.E)
def M (d : StripData) := if d.left then d.L else d.slope
def Z (d : StripData) := ((d.logQ.mul d.rank).add (d.logE.mul d.slope)).add (d.logV.mul d.M).neg
def base (d : StripData) := if d.tangent then (Span.nat 1).sub (d.c.mul d.c)
  else d.v.quad d.left
def budget (d : StripData) :=
  let a := (d.logB.mul d.rank).neg
  if d.tangent then a.add (Diff.plus (d.lam.mul (((Span.nat 1).sub
    ((Span.nat 2).mul d.v)).sub d.c))) else a
def P (d : StripData) := if d.tangent then
    (Diff.plus (((Span.nat 2).mul d.lam).mul d.v)).neg
  else
    let t := (Span.nat 2).mul d.v
    let a := if d.left then (Diff.plus ((Span.nat 1).sub t)).neg
      else Diff.plus (t.sub (Span.nat 1))
    (a.mul d.rank).div ((Span.nat 1).sub d.v)
def box (d : StripData) (tau factor expZ : Span) : StripBox :=
  ⟨d.v,d.n,d.Z,d.budget,d.P,d.M,tau,factor,expZ⟩
def check (d : StripData) (steps scale : ℕ) :=
  ((Span.nat 1).sub d.E).positive && ((Span.nat 1).sub d.v).positive &&
  d.logE.logCheck ((Span.nat 2).mul d.E) steps scale &&
  d.logQ.logCheck (d.E.quad false) steps scale &&
  d.logV.logCheck ((Span.nat 2).mul d.v) steps scale &&
  d.logB.logCheck d.base steps scale

structure Contains (d : StripData) (r : ℕ) (E L c lam v : ℝ) : Prop where
  arg : d.v.Has v
  trials : d.n.Has (↑(r-1:ℕ):ℝ)
  right : d.E.Has E
  lower : d.L.Has L
  join : d.c.Has c
  coeff : d.lam.Has lam
  half : d.left = true ↔ v < 1/2
  line : d.tangent = true ↔ v < (1-c)/2

variable {d : StripData} {r steps scale : ℕ} {F E L c lam v : ℝ}

theorem inputs (k : Knots r F E L c lam) (h : d.Contains r E L c lam v)
    (i : v ∈ Ico F E) (ok : d.check steps scale = true) (tau factor expZ : Span) :
    (d.box tau factor expZ).Input r F E L c lam v := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨he,hv⟩,le⟩,lq⟩,lv⟩,lb⟩ := ok
  have hv1 := i.2.trans k.hi
  have hr : d.rank.Has (r:ℝ) := by
    have hn := k.rank
    simpa [rank,Nat.cast_sub (by omega : 1 ≤ r)] using h.trials.add Span.one
  have hs : d.slope.Has (upperSlope r E) :=
    (hr.mul ((Span.two.mul h.right).sub Span.one (by linarith [k.e.1]))).div
      (Span.one.sub h.right k.hi.le) he
  have hm : d.M.Has (branch r E L v) := by
    unfold M branch
    simp only [h.half]
    split
    · exact h.lower
    · exact hs
  refine ⟨i,h.arg,h.trials,?_,?_,?_,hm⟩
  · have a := Diff.log (Span.two.mul h.right) le
    have b := Diff.log (h.right.quad k.hi.le false (by exact k.e.1.le)) lq
    have z := ((b.mul hr).add (a.mul hs)).add ((Diff.log (Span.two.mul h.arg) lv).mul hm).neg
    convert z using 1 <;> try rfl
    unfold logStrip topZ
    ring
  · have hc := Span.one.sub (h.join.mul h.join) (by nlinarith [k.join.1,k.join.2])
    dsimp only [box,budget]; unfold phi
    simp only [h.line]
    unfold base at lb
    simp only [h.line] at lb
    split
    · rename_i ht
      rw [ite_eq_left ht] at lb
      have z := ((Diff.log hc lb).mul hr).neg.add (Diff.positive (h.coeff.mul
        ((Span.one.sub (Span.two.mul h.arg) (by linarith [k.join.1])).sub h.join (by linarith))))
      convert z using 1
      rw [sq]; ring
    · rename_i ht
      rw [ite_eq_right ht] at lb
      have z := Diff.log (h.arg.quad hv1.le d.left (by simp only [h.half]; split <;> linarith)) lb
      convert (z.mul hr).neg using 1
      ring
  · dsimp only [box,P]; unfold phiP
    simp only [h.line]
    split
    · convert (Diff.positive ((Span.two.mul h.coeff).mul h.arg)).neg using 1
      ring
    · have hd : Diff.Has (if d.left then
          (Diff.plus ((Span.nat 1).sub ((Span.nat 2).mul d.v))).neg
          else Diff.plus (((Span.nat 2).mul d.v).sub (Span.nat 1))) (2*v-1) := by
        simp only [h.half]
        split
        · rw [← neg_sub]
          exact (Diff.positive (Span.one.sub (Span.two.mul h.arg) (by linarith))).neg
        · exact Diff.positive ((Span.two.mul h.arg).sub Span.one (by linarith))
      convert (hd.mul hr).div (Span.one.sub h.arg hv1.le) hv using 1
      ring
end StripData
end TwoColours.Cells
