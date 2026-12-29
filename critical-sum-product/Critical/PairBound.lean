module
public import Critical.Curvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Real Set
namespace Critical.Cert
variable {s q a : ℝ}

theorem variance_scale (hs : s ∈ Ioo (1:ℝ) 2) (hq : q ∈ Ioo (0:ℝ) 1)
    {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ((1-q)*x+q*y)^2 + ((s-1)*q^(2-s))*((1-q)*q*(y-x)^2) ≤
      (((1-q)*x^s+q*y^s)^(1/s))^2 := by
  rcases (hx.trans h).eq_or_lt with e|b
  · have d : x = 0 := by linarith
    rw [d,← e]
    simp only [mul_zero,add_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _
  have u : 0 < s := by linarith [hs.1]
  have f := variance_unit hs hq (x := x/y) ⟨div_nonneg hx b.le,(div_le_one b).mpr h⟩
  have e : (1-q)*x^s+q*y^s = ((1-q)*(x/y)^s+q)*y^s := by
    rw [div_rpow hx b.le,add_mul,mul_assoc,mul_comm ((x^s)/(y^s)),
      mul_div_cancel₀ _ (rpow_pos_of_pos b s).ne']
  have g := hq.1
  have v := sub_pos.mpr hq.2
  rw [e,mul_rpow (by positivity) (by positivity),← rpow_mul b.le,mul_one_div_cancel u.ne',rpow_one,mul_pow]
  convert mul_le_mul_of_nonneg_right f (sq_nonneg y) using 1
  field_simp

def strength (q s : ℝ) := (s-1)*q^(2-s)
def Good (a q s : ℝ) := a*q ≤ strength q s * ((1-a)*(1-q))

theorem pair_bound (hs : s ∈ Ioo (1:ℝ) 2) (ha : a ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hg : Good a q s)
    {x y b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (h : b ≤ c) :
    (1-a-q)*(√x*b^(1/s)) + a*(√y*b^(1/s)) + q*(√x*c^(1/s)) ≤
      √((1-a)*x+a*y) * ((1-q)*b+q*c)^(1/s) := by
  have l := ha.1
  have u := sub_pos.mpr ha.2
  have g := hq.1
  have d := sub_pos.mpr hq.2
  have hc := hb.trans h
  have sp : 0 < s := by linarith [hs.1]
  let B := b^(1/s)
  let C := c^(1/s)
  let Z := (1-q)*B+q*C
  let V := ((1-q)*b+q*c)^(1/s)
  have v : Z^2 + strength q s*((1-q)*q*(C-B)^2) ≤ V^2 := by
    have m := variance_scale hs hq (rpow_nonneg hb (1/s)) (rpow_le_rpow hb h (by positivity))
    rw [← rpow_mul hb,← rpow_mul hc,one_div,inv_mul_cancel₀ sp.ne',rpow_one,rpow_one] at m
    simpa only [B,C,Z,V,strength,one_div] using m
  have E : (1-a)*Z^2 + a*q^2*(C-B)^2 ≤ (1-a)*V^2 := by
    unfold Good at hg
    linarith only [mul_le_mul_of_nonneg_left v u.le,
      mul_le_mul_of_nonneg_right hg (mul_nonneg g.le (sq_nonneg (C-B)))]
  have eq : (1-a)*x+a*y = (1-a)*√x^2+a*√y^2 := by rw [sq_sqrt hx,sq_sqrt hy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (√_),sq_sqrt (by positivity)]
  let X := √x
  let Y := √y
  change ((1-a-q)*(X*B)+a*(Y*B)+q*(X*C))^2 ≤ ((1-a)*x+a*y)*V^2
  have w := mul_le_mul_of_nonneg_left E (show 0 ≤ (1-a)*x+a*y by positivity)
  rw [eq] at w ⊢
  change _ ≤ ((1-a)*X^2+a*Y^2)*V^2
  change ((1-a)*X^2+a*Y^2)*_ ≤ ((1-a)*X^2+a*Y^2)*_ at w
  unfold Z at w
  apply le_of_mul_le_mul_left _ u
  linarith only [w,mul_nonneg l.le (sq_nonneg ((1-a)*X*B - Y*((1-a-q)*B+q*C)))]
theorem good_of_small (hs : s ∈ Ioo (1:ℝ) 2) (ha : a ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (h : (2-s)*2 ≤ q*(1-a-q)) : Good a q s := by
  have l := hq.1
  have u := sub_pos.mpr hq.2
  have v := sub_pos.mpr hs.2
  have w : 1-1/q ≤ log q := by
    have g := log_le_sub_one_of_pos (inv_pos.mpr l)
    rw [log_inv] at g
    rw [one_div]; linarith
  have z : 1-(2-s)/q ≤ q^(2-s) := by
    rw [rpow_def_of_pos l]
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right w v.le,v,show (2-s)/q=(1/q)*(2-s) by ring]
  have b : 1-(1-a-q) ≤ strength q s := by
    have g := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hs.1.le)
    unfold strength
    have c : (2-s)/q ≤ (1-a-q)/2 := (div_le_iff₀ l).mpr (by linarith)
    have d : 2-s ≤ (2-s)/q := (le_div_iff₀ l).mpr (mul_le_of_le_one_right v.le hq.2.le)
    linarith only [c,d,g,mul_pos v (div_pos v l)]
  have n : 0 ≤ 1-a-q := nonneg_of_mul_nonneg_right (by linarith) l
  have e : (1-a)*(1-q) ≤ 1 :=
    (mul_le_of_le_one_left u.le (by linarith [ha.1])).trans (by linarith)
  unfold Good
  linarith only [mul_le_mul_of_nonneg_right b (mul_nonneg (sub_nonneg.mpr ha.2.le) u.le),
    mul_le_mul_of_nonneg_left e n]

open Finset in
theorem good_exists {r : ℕ} {p : Fin r → ℝ} (hp : Parameters p) (hr : 3 ≤ r) :
    ∃ s ∈ Ioo (1:ℝ) 2, ∀ i j, i ≠ j → Good (1-p i) (1-p j) s := by
  let R (b : Fin r × Fin r) := if b.1 = b.2 then 1 else
    (1-p b.2)*(1-(1-p b.1)-(1-p b.2))
  have g (i j : Fin r) (ne : i ≠ j) : 0 < 1-(1-p i)-(1-p j) := by
    have e := (One.rest_sum ne (fun a => 1-p a)).trans hp.critical
    linarith [sum_pos (fun a _ => (hp.omit a).1) (One.rest_ne hr i j)]
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨b,_,m⟩ := exists_min_image Finset.univ R univ_nonempty
  have v : 0 < R b := by unfold R; split; exact zero_lt_one; exact mul_pos (hp.omit _).1 (g _ _ ‹_›)
  have w : R b ≤ 1 := by simpa [R] using m (b.1,b.1) (mem_univ _)
  refine ⟨2-R b/2,⟨by linarith,by linarith⟩,fun i j ne =>
    good_of_small ⟨by linarith,by linarith⟩ (hp.omit i) (hp.omit j) ?_⟩
  have l := m (i,j) (mem_univ _)
  change R b ≤ _ at l
  rw [show R (i,j) = _ from ite_eq_right ne] at l
  linarith
end Critical.Cert
