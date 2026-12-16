module

public import Duchi.Operators
public import Duchi.Parameters

@[expose] public section

/-! From the paired geometric estimate to the scalar minimum. The lossPair
lemma uses Cauchy–Schwarz before replacing the geometric mean by t. -/

noncomputable section
namespace Duchi
open Real

def base (t : ℝ) := 3/t - 3
def U (a c t : ℝ) := a*(3/t+3+t) + c/t^2
def F (a c s : ℝ) := base √(1-s^2) + U a c √(1-s^2)/s
def Minimum (a c M : ℝ) := ∃ s, arc s ∧ F a c s = M ∧ ∀ y, arc y → M ≤ F a c y

lemma lossPair {g h v t x : ℝ} (gp : 0 < g) (g1 : g ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (vp : 0 < v) (v1 : v ≤ 1) (et : t^2 = g*h) (xp : 0 ≤ x) (ex : x^2 = 1-t^2) :
    2*(g*h*v)*max 0 (v-x) ≤ max 0 (loss g v) + max 0 (loss h v) := by
  rcases le_total v x with l|l
  · rw [max_eq_left (sub_nonpos.mpr l),mul_zero]
    positivity
  let y := √(1-g^2)
  let z := √(1-h^2)
  let w := √(1-v^2)
  have ey : y^2 = 1-g^2 := sq_sqrt (by nlinarith)
  have ez : z^2 = 1-h^2 := sq_sqrt (by nlinarith)
  have ew : w^2 = 1-v^2 := sq_sqrt (by nlinarith)
  have a : 2*w^2 ≤ g^2+h^2 := by nlinarith [sq_nonneg (g-h)]
  have b : y^2+z^2 ≤ 2*x^2 := by nlinarith [sq_nonneg (g-h)]
  have cs : (g*y+h*z)^2 ≤ (g^2+h^2)*(y^2+z^2) := by nlinarith [sq_nonneg (g*z-h*y)]
  have d : w*(g*y+h*z) ≤ (g^2+h^2)*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left cs (sq_nonneg w),
      mul_le_mul_of_nonneg_left (mul_le_mul a b (by positivity) (by positivity))
        (show 0 ≤ g^2+h^2 by positivity)]
  rw [max_eq_right (sub_nonneg.mpr l)]
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  unfold loss
  unfold w y z at d
  linarith only [mul_le_mul_of_nonneg_left d vp.le,
    mul_nonneg (sq_nonneg (g-h)) (mul_nonneg vp.le (sub_nonneg.mpr l))]

lemma Hpair {g h t : ℝ} (gp : 0 < g) (hp : 0 < h) (tp : 0 < t)
    (et : t^2 = g*h) : 2*t ≤ g+h ∧ 2*H t ≤ H g + H h := by
  have e : 2*t ≤ g+h := by nlinarith [sq_nonneg (g-h)]
  have q : 2*t^2 ≤ g^2+h^2 := by nlinarith [sq_nonneg (g-h)]
  have r : 2*t^3 ≤ g^3+h^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    have u : (t^2)^3 = (g*h)^3 := by rw [et]
    linarith only [u,sq_nonneg (g^3-h^3)]
  unfold H
  exact ⟨e,by linarith⟩

lemma denorm {a c t v : ℝ} (tp : 0 < t) (vp : 0 < v) (x : ℝ) :
    2*(3+(base t + max 0 (v-x) + U a c t/v))*(t^2*v) =
      6*t*v + 2*(t^2*v)*max 0 (v-x) + 2*a*H t + 2*c := by
  unfold base U H
  field_simp
  ring

lemma reduceScalar {a c M : ℝ} (ap : 0 ≤ a)
    (hM : ∀ t x v : ℝ, 0 < t → t ≤ 1 → 0 ≤ x → x^2 = 1-t^2 → 0 < v →
      M ≤ base t + max 0 (v-x) + U a c t/v) :
    Scalar a c (3+M) := by
  intro g h v gp g1 hp h1 vp v1
  let t := √(g*h)
  have tp : 0 < t := by unfold t; positivity
  have et : t^2 = g*h := sq_sqrt (by positivity)
  have t1 : t ≤ 1 := by nlinarith [mul_le_mul g1 h1 hp.le zero_le_one]
  let x := √(1-t^2)
  have xp : 0 ≤ x := sqrt_nonneg _
  have ex : x^2 = 1-t^2 := sq_sqrt (by nlinarith)
  have m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (hM t x v tp t1 xp ex vp) 3) (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ t^2*v by positivity)
  rw [denorm tp vp, et] at m
  obtain ⟨p,q⟩ := Hpair gp hp tp et
  unfold side
  linarith only [m,lossPair gp g1 hp h1 vp v1 et xp ex,
    mul_le_mul_of_nonneg_right p vp.le, mul_le_mul_of_nonneg_left q ap]

end Duchi
