module

public import BollobasScott.RankFourFull.Interface

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

/-- The signed feedback tilt. -/
def tilt (x : ℝ) := 53/125*x + x^3/20
def slow (x : ℝ) := x - tilt x * (1-x^2)
def fastPoly (x : ℝ) := x - (23/100+98/100*x)*x^3*(1-x)
def fastRatio (x : ℝ) := 1 - (1-slow x)/(1+tilt x)
def fast (x : ℝ) :=
  if 0 ≤ x then max (fastPoly x) (fastRatio x)
  else -max (fastPoly (-x)) (fastRatio (-x))

/-- Prices are used only at the interior crossing. -/
def price (x : ℝ) := (1+tilt x)/(1-slow x)
def premium (x : ℝ) := (price x + price (-x))/2 - 1

theorem tilt_mono : StrictMono tilt := by
  intro a b h
  unfold tilt
  linarith only [h,mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg (a+b)),
    mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg a),
    mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg b)]

theorem tilt_neg (x : ℝ) : tilt (-x) = -tilt x := by unfold tilt; ring
theorem slow_neg (x : ℝ) : slow (-x) = -slow x := by unfold slow; rw [tilt_neg]; ring
theorem fast_neg (x : ℝ) : fast (-x) = -fast x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [fast,ite_eq_left (by linarith : 0 ≤ -x),fast,ite_eq_right h.not_ge,neg_neg]
  · subst x; norm_num [fast,fastPoly,fastRatio,slow,tilt]
  rw [fast,ite_eq_right (by linarith : ¬ 0 ≤ -x),neg_neg,fast,ite_eq_left h.le]

theorem fast_endpoint : fast 1 = 1 := by norm_num [fast,fastPoly,fastRatio,slow,tilt]

theorem tilt_bound {x : ℝ} (h : |x| ≤ 1) : |tilt x| ≤ 237/500 := by
  have a := tilt_mono.monotone (abs_le.mp h).1
  have b := tilt_mono.monotone (abs_le.mp h).2
  norm_num [tilt] at a b ⊢
  exact abs_le.mpr ⟨a,b⟩

theorem price_slow {x : ℝ} (h : |x| < 1) : price x * (1-slow x) = 1+tilt x := by
  have b := abs_le.mp (tilt_bound h.le)
  have m := abs_lt.mp h
  have p : 0 < 1 + tilt x * (1+x) := by
    linarith only [mul_le_mul_of_nonneg_right b.1 (show 0 ≤ 1+x by linarith),m.2]
  have a : 0 < 1-slow x := by
    unfold slow
    linarith only [mul_pos (show 0 < 1-x by linarith) p]
  exact div_mul_cancel₀ _ a.ne'

omit [Fintype ι] in
theorem tilt_increasing (x : State ι → ℝ) (order : ∀ i s, 0 ≤ deriv i x s) :
    ∀ i s, 0 ≤ deriv i (fun t => tilt (x t)) s := by
  intro i s
  have p := order i s
  unfold deriv spin at p ⊢
  by_cases h : s i = 0 <;> simp only [h,ite_true,ite_false] at p ⊢
  · linarith only [tilt_mono.monotone (show x (flip i s) ≤ x s by linarith)]
  · linarith only [tilt_mono.monotone (show x s ≤ x (flip i s) by linarith)]

end
end BollobasScott.RankFour.Full
