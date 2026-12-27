module

public import SixCosts
public import SixCell

@[expose] public section

open Set
namespace TwoColours.Six
open Reduced

def cutFr := (Fr.nat 12).div (Fr.nat 25)
def slopeFr :=
  ((Fr.nat 24).div (Fr.nat 25)).mul (((Fr.nat 624).div (Fr.nat 625)).pow 5)
def lineFr (l : Fr) :=
  (((Fr.nat 624).div (Fr.nat 625)).pow 6).sub (slopeFr.mul (cutFr.sub l))
def leftAFr (l w : Fr) :=
  (Fr.nat 1).lo (((((Fr.nat 4).mul w).mul ((Fr.nat 1).sub w)).pow 6).div (lineFr l))
def leftGFr (l w u t d : Fr) :=
  let q := (Fr.nat 1).sub w
  let neg := (((w.mul slopeFr).mul t).div (lineFr l)).add (((Fr.nat 5).mul w).mul d)
  (((Fr.nat 6).mul u).mul q).sub (neg.mul q)
def rightGFr (l u d : Fr) :=
  ((Fr.nat 6).mul u).sub (((Fr.nat 5).mul ((Fr.nat 1).sub l)).mul d)
def knot (l y : Fr) := l.add (((Fr.nat 1).sub l).mul y)
def leftCheck (A B : ℕ → Fr) (l w u t d hi lo R S : Fr) :=
  let a := leftAFr l w
  let g := leftGFr l w u t d
  let c := (a.mul (w.hi (t.div ((Fr.nat 3).mul ((Fr.nat 1).sub hi))))).div (u.mul g)
  !(g.le (Fr.nat 0)) &&
    costs A B a ((a.mul w).div g) c lo hi d ((Fr.nat 1).sub w) u R S
def rightCheck (A B : ℕ → Fr) (l w u d hi lo R S : Fr) :=
  let g := rightGFr l u d
  !(g.le (Fr.nat 0)) &&
    costs A B (Fr.nat 1) ((Fr.nat 1).div g) ((Fr.nat 1).div (u.mul g))
      lo hi d ((Fr.nat 1).sub w) u R S

def check (A B : ℕ → Fr) (l w hi lo R S V : Fr) : Bool :=
  let u := knot l hi
  let t := knot w lo
  let d := (t.sub u).div (w.sub l)
  !(w.le l) && !((Fr.nat 1).le w) &&
    !(u.le (Fr.nat 0)) && !(t.le u) &&
    lo.le hi && hi.le ((Fr.nat 1).div (Fr.nat 4)) &&
    V.le S && ((R.mul hi).mul (((Fr.nat 1).sub l).pow 2)).le S &&
    (if w.le cutFr then leftCheck A B l w u t d hi lo R S
     else cutFr.le l && rightCheck A B l w u d hi lo R S)


private lemma strict (a b : Fr) : (!a.le b) = true ↔ b.val < a.val := by
  rw [← not_le,← Fr.vle]
  cases a.le b <;> decide

private lemma cut_val : cutFr.val = 12/25 := by norm_num [cutFr]
private lemma slope_val : slopeFr.val = slope := by
  simp only [slopeFr,slope,Fr.vdiv,Fr.vpow,Fr.vmul,Nat.cast_ofNat,Fr.vnat]

variable {A B : ℕ → Fr} {l w hi lo R S V u t d : Fr}

private lemma knot_val {x : Fr} (hx : x.val < 1) (z : Fr) :
    (knot x z).val = x.val+(1-x.val)*z.val := by
  simp [knot,max_eq_right (sub_nonneg.mpr hx.le)]

private lemma line_val (hl : l.val < 12/25) : (lineFr l).val = line l.val := by
  have ht := (tau_mem (show l.val ∈ Ico (0:ℝ) 1 from ⟨l.nn,by linarith⟩)).1
  rw [show tau l.val = line l.val from ite_eq_left hl] at ht
  simp only [lineFr,Fr.vsub,Fr.vmul,slope_val,cut_val,Fr.vpow,Fr.vdiv,
    Fr.vnat,Nat.cast_ofNat,max_eq_right (sub_nonneg.mpr hl.le)]
  rw [show (624/625:ℝ)^6 - slope*(12/25-l.val) = line l.val by unfold line; ring]
  exact max_eq_right ht.le

private lemma leftA_val (hl : l.val < 12/25) (hw : w.val < 1) :
    (leftAFr l w).val = leftA l.val w.val := by
  simp only [leftAFr,leftA,curve,Fr.vlo,Fr.vdiv,Fr.vpow,Fr.vmul,Fr.vsub,Fr.vnat,
    Nat.cast_one,Nat.cast_ofNat,max_eq_right (sub_nonneg.mpr hw.le),line_val hl]

private lemma leftG_val (hl : l.val < 12/25) (hw : w.val < 1) :
    (leftGFr l w u t d).val = max 0 (leftG l.val w.val u.val t.val d.val) := by
  simp only [leftGFr,leftG,Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vadd,Fr.vnat,
    Nat.cast_one,Nat.cast_ofNat,max_eq_right (sub_nonneg.mpr hw.le),line_val hl,slope_val]
  congr 1
  ring

private lemma rightG_val (hl : l.val < 1) :
    (rightGFr l u d).val = max 0 (rightG l.val u.val d.val) := by
  simp only [rightGFr,rightG,Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,
    max_eq_right (sub_nonneg.mpr hl.le)]

/-- A strictly positive truncated difference is the actual difference. -/
private lemma recover {g : Fr} {x : ℝ} (h : g.val = max 0 x) (hg : 0 < g.val) :
    g.val = x ∧ 0 < x := by
  have hx : 0 < x := by
    rw [h,lt_max_iff] at hg
    exact hg.resolve_left (lt_irrefl _)
  exact ⟨h.trans (max_eq_right hx.le),hx⟩

theorem check_ok (hc : check A B l w hi lo R S V = true)
    (hp : ∀ v ∈ Ico l.val w.val, 0 < v → Cells.Price 5 (v/(1-v)) (tau v) R.val) :
    Chain (fun j => (A j).val) (fun j => (B j).val) l.val w.val
      (l.val+(1-l.val)*hi.val) (w.val+(1-w.val)*lo.val) S.val V.val := by
  simp only [check,Bool.and_eq_true,strict,Fr.vle,Fr.vnat,Nat.cast_one,Nat.cast_zero,
    Nat.cast_ofNat,Fr.vdiv,Fr.vpow,Fr.vmul,Fr.vsub,cut_val] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlw,hw⟩,hu⟩,hut⟩,hord⟩,hhi⟩,hv⟩,hs⟩,branch⟩ := hc
  have hl := hlw.trans hw
  rw [max_eq_right (sub_nonneg.mpr hl.le)] at hs
  have hd : 0 < (((knot w lo).sub (knot l hi)).div (w.sub l)).val := by
    rw [Fr.vdiv,Fr.vsub,Fr.vsub,max_eq_right (sub_nonneg.mpr hut.le),
      max_eq_right (sub_nonneg.mpr hlw.le)]
    exact div_pos (sub_pos.mpr hut) (sub_pos.mpr hlw)
  have he : (((knot w lo).sub (knot l hi)).div (w.sub l)).val =
      ((w.val+(1-w.val)*lo.val)-(l.val+(1-l.val)*hi.val))/(w.val-l.val) := by
    rw [Fr.vdiv,Fr.vsub,Fr.vsub,max_eq_right (sub_nonneg.mpr hut.le),
      max_eq_right (sub_nonneg.mpr hlw.le),knot_val hw,knot_val hl]
  rw [knot_val hl] at hu
  split at branch
  next h =>
    have hleft := hlw.trans_le h
    simp only [leftCheck,Bool.and_eq_true,strict,Fr.vnat,Nat.cast_zero] at branch
    obtain ⟨eg,hg⟩ := recover (leftG_val hleft hw) branch.1
    rw [knot_val hl,knot_val hw] at hg
    have left := costs_ok hhi branch.2
    simp only [Fr.vdiv,Fr.vmul,Fr.vhi,Fr.vsub,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,
      leftA_val hleft hw,eg,knot_val hl,knot_val hw,max_eq_right (sub_nonneg.mpr hw.le),
      max_eq_right (sub_nonneg.mpr (show hi.val ≤ 1 by linarith))] at left
    refine cell l.nn hw hlw lo.nn hord hhi hu hd he R.nn S.nn hv hs
      (fun _ hm hv0 _ hh hy => left_upper l.nn h hu hd hhi hm hv0 hh hy hg) hp ?_
    simpa only [Fr.vdiv,Fr.vsub,knot_val hl,knot_val hw] using left
  next _ =>
    simp only [rightCheck,Bool.and_eq_true,strict,Fr.vnat,Nat.cast_zero,Fr.vle,cut_val] at branch
    obtain ⟨eg,hg⟩ := recover (rightG_val hl) branch.2.1
    rw [knot_val hl] at hg
    have right := costs_ok hhi branch.2.2
    simp only [Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one,
      eg,knot_val hl,max_eq_right (sub_nonneg.mpr hw.le)] at right
    refine cell l.nn hw hlw lo.nn hord hhi hu hd he R.nn S.nn hv hs
      (fun _ hm _ _ hh hy => right_upper branch.1 hw hu hd hhi hm hh hy hg) hp ?_
    simpa only [Fr.vdiv,Fr.vsub,knot_val hl,knot_val hw] using right

end TwoColours.Six
