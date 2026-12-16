module

public import Duchi.Operators

@[expose] public section

noncomputable section
namespace Duchi
open Real

lemma smallLoss {g v : ℝ} (gp : 0 < g) (g1 : g ≤ 1) (vp : 0 < v) (v1 : v ≤ 1) :
    g*v*√(1-v^2)*√(1-g^2) ≤ 3*g*v*(1-g) + 13/30*g^2*(1-v) := by
  have vg : 0 ≤ 1-v := by linarith
  have gg : 0 ≤ 1-g := by linarith
  rcases le_total g (4/5) with h|h
  · have s : √(1-g^2) ≤ 3*(1-g) := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have t : √(1-v^2) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    have e := mul_le_mul_of_nonneg_left (mul_le_mul t s (sqrt_nonneg _) zero_le_one)
      (mul_pos gp vp).le
    linarith [show 0 ≤ g^2*(1-v) by positivity]
  have s : √(1-v^2)*√(1-g^2) ≤ 2*√((1-v)*(1-g)) := by
    rw [← sqrt_mul (by nlinarith), ← show √4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul (show 1-v^2 ≤ 2*(1-v) by nlinarith)
      (show 1-g^2 ≤ 2*(1-g) by nlinarith) (by nlinarith) (by positivity)]
  let x := 3*g*v*(1-g)
  let y := 13/30*g^2*(1-v)
  have m : (g*v*√((1-v)*(1-g)))^2 ≤ x*y := by
    rw [mul_pow, sq_sqrt (by positivity)]
    unfold x y
    linarith only [mul_le_mul_of_nonneg_right (show v ≤ 13/10*g by linarith)
      (show 0 ≤ g^2*v*(1-v)*(1-g) by positivity)]
  have r : 2*(g*v*√((1-v)*(1-g))) ≤ x+y := by
    have xp : 0 ≤ x := by unfold x; positivity
    have yp : 0 ≤ y := by unfold y; positivity
    nlinarith only [m, sq_nonneg (x-y), xp, yp]
  change _ ≤ x+y
  linarith only [r,mul_le_mul_of_nonneg_left s (mul_pos gp vp).le]

lemma smallSide {a c g v : ℝ} (ha : 1/5 ≤ a) (hc : 1/30 ≤ c)
    (gp : 0 < g) (g1 : g ≤ 1) (vp : 0 < v) (v1 : v ≤ 1) :
    (4+7*a+c)*g^2*v ≤ side a c g v := by
  have hh : 7*g^2 ≤ H g := by
    unfold H
    linarith only [show 0 ≤ g*(1-g)*(3-g) from
      mul_nonneg (mul_nonneg gp.le (by linarith)) (by linarith)]
  have e := mul_le_mul_of_nonneg_left hh (show 0 ≤ a by linarith)
  have f := mul_le_mul_of_nonneg_left (show g^2 ≤ 1 by nlinarith) (show 0 ≤ c by linarith)
  have d := mul_le_mul_of_nonneg_right (show 13/30 ≤ 7*a+c-v by linarith)
    (mul_nonneg (sq_nonneg g) (show 0 ≤ 1-v by linarith))
  have l := le_max_right 0 (loss g v)
  unfold side
  unfold loss at *
  linarith only [l,d,e,f,smallLoss gp g1 vp v1]

lemma smallScalar {a c : ℝ} (ha : 1/5 ≤ a) (hc : 1/30 ≤ c) :
    Scalar a c (4+7*a+c) := by
  intro g h v gp g1 hp h1 vp v1
  linarith only [smallSide ha hc gp g1 vp v1, smallSide ha hc hp h1 vp v1,
    mul_nonneg (sq_nonneg (g-h)) (mul_pos (show 0 < 4+7*a+c by linarith) vp).le]
end Duchi
