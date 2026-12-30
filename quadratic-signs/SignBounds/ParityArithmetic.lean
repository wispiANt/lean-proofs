module
public import SignBounds.OpenSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace QuadraticSigns.Parity
open Finset
variable {n : ℕ}

/-- Three reciprocal lower bounds, cleared of denominators. -/
theorem triple (X Y Z p q r k : ℝ) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hk : 0 ≤ k) (hp : k ≤ X*p) (hq : k ≤ Y*q) (hr : k ≤ Z*r) :
    9*k ≤ (X+Y+Z)*(p+q+r) := by
  let u := (X+Y+Z)/3
  have aux (x y : ℝ) (h : 0 < x) (e : k ≤ x*y) : k*(2*u-x) ≤ u^2*y := by
    apply le_of_mul_le_mul_left _ h
    linarith only [mul_nonneg hk (sq_nonneg (u-x)), mul_le_mul_of_nonneg_left e (sq_nonneg u)]
  have h1 := aux X p hx hp
  have h2 := aux Y q hy hq
  have h3 := aux Z r hz hr
  apply le_of_mul_le_mul_left _ (show 0 < X+Y+Z by positivity)
  unfold u at h1 h2 h3
  linarith only [h1,h2,h3]

/-- Probabilities, constant terms and means of the positive parts, respectively. -/
structure Branch where
  p : ℝ
  b : ℝ
  a : ℝ

def Valid (M q : ℝ) (x : Branch) : Prop :=
  0 ≤ x.p ∧
  (0 ≤ x.b → 1/8 ≤ x.p) ∧
  (0 < x.b → q ≤ 2*x.p ∧ x.b*(1-2*x.p) ≤ M) ∧
  (x.b < 0 → M + q*x.b ≤ x.a ∧ (x.p ≤ 1/8 → x.a ≤ x.p*(8*x.a-7*x.b)))

theorem one_pos {M q : ℝ} (x y z w : Branch)
    (hx : Valid M q x) (hy : Valid M q y) (hz : Valid M q z) (hw : Valid M q w)
    (hb : x.b+y.b+z.b+w.b = 0) (hx' : 0 < x.b)
    (hy' : y.b < 0) (hz' : z.b < 0) (hw' : w.b < 0) :
    3/8 ≤ x.p+y.p+z.p+w.p := by
  have ht := hx.2.1 hx'.le
  obtain ⟨hq,hm⟩ := hx.2.2.1 hx'
  by_cases ht' : 3/8 ≤ x.p
  · linarith [hy.1,hz.1,hw.1]
  let A := x.b*(1-2*x.p)
  let b := 7-16*x.p
  have hb' : 0 < b := by unfold b; linarith
  have hA : 0 < A := mul_pos hx' (by linarith)
  let X := fun y : Branch => 8*A-b*y.b
  let Y := fun y : Branch => b*y.p+2*x.p
  have hX (v : Branch) (hv : v.b < 0) : 0 < X v := by
    unfold X; linarith [mul_neg_of_pos_of_neg hb' hv]
  have hXY (v : Branch) (hv : Valid M q v) (hv' : v.b < 0) : 7*A ≤ X v * Y v := by
    obtain ⟨ha,hp⟩ := hv.2.2.2 hv'
    have hl : A + 2*x.p*v.b ≤ v.a := by
      unfold A
      linarith only [ha,hm,mul_le_mul_of_nonpos_right hq hv'.le]
    have h0 : A+2*x.p*v.b ≤ X v*v.p := by
      rcases le_total v.p (1/8) with h|h
      · unfold X b
        linarith only [hp h,mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-8*v.p by linarith)]
      · have e := mul_le_mul_of_nonneg_left h (hX v hv').le
        unfold X b at e ⊢
        linarith only [e,hv']
    have h1 := mul_le_mul_of_nonneg_left h0 hb'.le
    unfold X b at h1
    unfold X Y b
    linarith only [h1]
  have h := triple _ _ _ _ _ _ _ (hX y hy') (hX z hz') (hX w hw')
    (by positivity : 0 ≤ 7*A) (hXY y hy hy') (hXY z hz hz') (hXY w hw hw')
  have he : X y + X z + X w = x.b*(31-64*x.p) := by
    unfold X b A
    linear_combination -(7-16*x.p)*hb
  rw [he] at h
  have h' : 63*(1-2*x.p) ≤ (31-64*x.p)*(b*(y.p+z.p+w.p)+6*x.p) := by
    apply le_of_mul_le_mul_left _ hx'
    unfold A Y at h
    linarith only [h]
  apply le_of_mul_le_mul_left _ (show 0 < (31-64*x.p)*b from mul_pos (by linarith) hb')
  unfold b at h' ⊢
  have hnn : 0 ≤ (3-8*x.p)*(7-16*x.p)*(64*x.p-7) :=
    mul_nonneg (mul_nonneg (by linarith) hb'.le) (by linarith)
  linarith only [h',hnn]

theorem star {M q : ℝ} (x y z w : Branch)
    (hx : Valid M q x) (hy : Valid M q y) (hz : Valid M q z) (hw : Valid M q w)
    (hb : x.b+y.b+z.b+w.b = 0)
    (hxy : 1/4 ≤ x.p+y.p) (hxz : 1/4 ≤ x.p+z.p) :
    3/8 ≤ x.p+y.p+z.p+w.p := by
  by_cases hy' : 0 ≤ y.b
  · linarith [hy.2.1 hy', hw.1]
  by_cases hz' : 0 ≤ z.b
  · linarith [hz.2.1 hz', hw.1]
  by_cases hw' : 0 ≤ w.b
  · linarith [hw.2.1 hw', hy.1]
  exact one_pos x y z w hx hy hz hw hb (by linarith)
    (lt_of_not_ge hy') (lt_of_not_ge hz') (lt_of_not_ge hw')

def Pair (x y : Branch) := 0 ≤ x.b+y.b → 1/4 ≤ x.p+y.p

theorem four {M q : ℝ} (x y z w : Branch)
    (hx : Valid M q x) (hy : Valid M q y) (hz : Valid M q z) (hw : Valid M q w)
    (hb : x.b+y.b+z.b+w.b = 0)
    (hxy : Pair x y) (hxz : Pair x z) (hxw : Pair x w)
    (hyz : Pair y z) (hyw : Pair y w) (hzw : Pair z w) :
    3/8 ≤ x.p+y.p+z.p+w.p := by
  have h₁ : 1/4 ≤ x.p+y.p ∨ 1/4 ≤ z.p+w.p :=
    (le_total 0 (x.b+y.b)).imp hxy (fun h => hzw (by linarith))
  have h₂ : 1/4 ≤ x.p+z.p ∨ 1/4 ≤ y.p+w.p :=
    (le_total 0 (x.b+z.b)).imp hxz (fun h => hyw (by linarith))
  have h₃ : 1/4 ≤ x.p+w.p ∨ 1/4 ≤ y.p+z.p :=
    (le_total 0 (x.b+w.b)).imp hxw (fun h => hyz (by linarith))
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
  · exact star x y z w hx hy hz hw hb h₁ h₂
  · linarith [hw.1]
  · linarith [hz.1]
  · linarith [star y x w z hy hx hw hz (by linarith) (by linarith) h₂]
  · linarith [hy.1]
  · linarith [star z w x y hz hw hx hy (by linarith) h₁ (by linarith)]
  · linarith [star w z y x hw hz hy hx (by linarith) (by linarith) (by linarith)]
  · linarith [hx.1]
end QuadraticSigns.Parity
