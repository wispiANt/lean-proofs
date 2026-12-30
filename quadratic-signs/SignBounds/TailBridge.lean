module
public import SignBounds.TailTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Translate unscaled two-cell and variance bounds into the integer-grid proof. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail

def rate (q : ℝ) : ℝ :=
  if q ≤ 1/2 then 3/2-2*q else
    (7/2-2*q-√((7/2-2*q)^2-8*(1-q)))/2

def share (x d : ℝ) : ℝ := (√(x*(1-d)) + √((1-x)*d))^2

theorem scale_rate (q : ℝ) : lam (D*q) = D*rate q := by
  have h : 2*((D:ℝ)*q) ≤ D ↔ q ≤ 1/2 := by norm_num [D]; constructor <;> intro <;> linarith
  unfold lam rate
  simp only [h]
  split
  · ring
  · rw [show (7*(D:ℝ)/2-2*(D*q))^2-8*D*(D-D*q) =
          (D:ℝ)^2*((7/2-2*q)^2-8*(1-q)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Dpos.le]
    ring

theorem scale_mass (x d : ℝ) : mass (D*x) (D*d) = D*share x d := by
  unfold mass share
  rw [show (D:ℝ)*x*(D-D*d) = (D:ℝ)^2*(x*(1-d)) by ring,
      show (D-D*x)*((D:ℝ)*d) = (D:ℝ)^2*((1-x)*d) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Dpos.le]
  apply (div_eq_iff Dpos.ne').mpr
  ring

theorem scale_cells (x d a b s : ℝ)
    (hs : share x d*rate a + (1-share x d)*rate b ≤ s) :
    mass (D*x) (D*d) * lam (D*a) + (D-mass (D*x) (D*d))*lam (D*b) ≤ D*(D*s) := by
  rw [scale_mass, scale_rate, scale_rate]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (D:ℝ))]

/-- The consequences of the two comparisons (B) and the enlarged-mean
variance estimate (D). Here x and y are the first-cell fractions for four
and five coordinates, a,b and c,e the two highest conditional probabilities. -/
structure Bounds where
  d : ℝ
  x : ℝ
  y : ℝ
  s : ℝ
  t : ℝ
  μ : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  hd : 0 ≤ d
  hd' : d ≤ 3/20
  hx : 1/8 ≤ x
  hx' : x ≤ 83/128
  hy : 0 ≤ y
  hy' : y ≤ 1/2
  hs : 0 ≤ s
  ht : 0 ≤ t
  hst : s+4*t ≤ 2
  hm : 0 ≤ μ
  hm' : μ ≤ 1-x-b/(16/15)
  ha : a ≤ 1
  hb : b ≤ 1
  hc : c ≤ 1
  he : e ≤ 1
  hb0 : 0 ≤ b
  ha' : a ≤ (16/15)*x
  hb' : b ≤ a
  hb'' : b ≤ (16/15)*(1-x)
  hc' : c ≤ (32/15)*y
  he' : e ≤ c
  he'' : e ≤ (32/15)*(1-y)-3/4
  four : share x d * rate a + (1-share x d)*rate b ≤ s
  five : share y d * rate c + (1-share y d)*rate e ≤ s-t
  variance : ∀ v : ℝ, 9/20-3*d ≤ v → v < s →
    (s-v)^2*(1-d) ≤ d*min (v*(s+4*t-v)) (v*(s+t-v)+4*t*(s+4*t)*μ)

theorem scale_variance (P : Bounds) (v : ℝ)
    (hv : 10800000-3*(D*P.d) ≤ v) (hs : v < D*P.s) :
    (D*P.s-v)^2*(D-D*P.d) ≤ D*P.d*v*(D*P.s+4*(D*P.t)-v) ∧
    D*(D*P.s-v)^2*(D-D*P.d) ≤ D*P.d*(D*v*(D*P.s+D*P.t-v)+4*(D*P.t)*
      (D*P.s+4*(D*P.t))*(D*P.μ)) := by
  have ha : 9/20-3*P.d ≤ v/D := by
    apply (le_div_iff₀ Dpos).mpr
    norm_num [D] at hv ⊢
    linarith
  have hb : v/D < P.s := (div_lt_iff₀ Dpos).mpr (by linarith)
  have h := P.variance _ ha hb
  have h1 := h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) P.hd)
  have h2 := h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) P.hd)
  norm_num [D] at h1 h2 ⊢
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

theorem contradiction (P : Bounds) : False := by
  apply exclude
    { d := D*P.d, x := D*P.x, y := D*P.y, s := D*P.s, t := D*P.t, μ := D*P.μ
      a := D*P.a, b := D*P.b, c := D*P.c, e := D*P.e
      hd := mul_nonneg Dpos.le P.hd
      hd' := by norm_num [D]; linarith [P.hd']
      hx := by norm_num [D]; linarith [P.hx]
      hx' := by norm_num [D]; linarith [P.hx']
      hy := mul_nonneg Dpos.le P.hy
      hy' := by norm_num [D]; linarith [P.hy']
      hs := mul_nonneg Dpos.le P.hs
      ht := mul_nonneg Dpos.le P.ht
      hst := by norm_num [D]; linarith [P.hst]
      hm := mul_nonneg Dpos.le P.hm
      hm' := by norm_num [D]; linarith [P.hm']
      ha := by norm_num [D]; linarith [P.ha]
      hb := by norm_num [D]; linarith [P.hb]
      hc := by norm_num [D]; linarith [P.hc]
      he := by norm_num [D]; linarith [P.he]
      hb0 := mul_nonneg Dpos.le P.hb0
      ha' := by norm_num [D]; linarith [P.ha']
      hb' := mul_le_mul_of_nonneg_left P.hb' Dpos.le
      hb'' := by norm_num [D]; linarith [P.hb'']
      hc' := by norm_num [D]; linarith [P.hc']
      he' := mul_le_mul_of_nonneg_left P.he' Dpos.le
      he'' := by norm_num [D]; linarith [P.he'']
      four := scale_cells _ _ _ _ _ P.four
      five := by rw [← mul_sub]; exact scale_cells _ _ _ _ _ P.five
      variance := scale_variance P }

end QuadraticSigns.Tail
