module
public import Critical.PowerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {S : Finset (Fin r)}
    {D : Fin r → Family n} {α τ x ε : ℝ}

theorem minor_mem (hx : x ∈ Set.Icc (0:ℝ) 1) : minor x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min hx.1 (sub_nonneg.mpr hx.2),(min_le_left _ _).trans hx.2⟩

theorem J_sq_le (hx : x ∈ Set.Icc (0:ℝ) 1) : J x ^ 2 ≤ x := by
  rcases hx.1.eq_or_lt with a|a
  · simp [← a,J]
  have h := log_le_sub_one_of_pos (inv_pos.mpr a)
  rw [log_inv] at h
  rw [J,mul_pow,sq_sqrt (by linarith [log_nonpos a.le hx.2])]
  have g : 1-log x ≤ x⁻¹ := by linarith
  exact (mul_le_mul_of_nonneg_left g (sq_nonneg x)).trans_eq (by field_simp)

def spread (τ x : ℝ) := √(6*τ)*J x+8*τ*√x

theorem spread_nonneg (t : 0 < τ) (h : 0 ≤ x) : 0 ≤ spread τ x := by
  unfold spread J; positivity

theorem spread_sq (t : 0 < τ) (h : τ ≤ 1/3) (a : x ∈ Set.Icc (0:ℝ) 1) :
    (x^(1/(1+τ)))^2-x^2 ≤ spread τ x ^ 2 ∧ spread τ x ^ 2 ≤ 60*τ*x := by
  have y := a.1
  have v := power_gap a t h
  have j : 0 ≤ J x := by unfold J; positivity
  have c : (√(6*τ)*J x)^2 = 6*τ*J x^2 := by rw [mul_pow,sq_sqrt (by positivity)]
  have d : (8*τ*√x)^2 = 64*τ^2*x := by rw [mul_pow,sq_sqrt y]; ring
  unfold spread
  constructor
  · linarith only [v,c,d,mul_nonneg (show 0 ≤ √(6*τ)*J x by positivity)
      (show 0 ≤ 8*τ*√x by positivity)]
  linarith only [sq_nonneg (√(6*τ)*J x-8*τ*√x),c,d,mul_le_mul_of_nonneg_left (J_sq_le a) t.le,
    mul_le_mul_of_nonneg_right h (mul_nonneg t.le y),mul_nonneg t.le y]

theorem covariance_bound (hp : Parameters p) (hi : i ∉ S) (ha : 0 < α) (u : α ≤ p i)
    (b : share p S ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3) (w : 2*share p S ≤ τ*α^2)
    (D : Fin r → Family n) :
    |covariance p S D i| ≤ √(success p S D*(1-success p S D))*spread τ (minor (μ (1-p i) (D i))) := by
  have m := success_mem hp S D
  have v := mul_nonneg m.1 (sub_nonneg.mpr m.2)
  have c := control_small (hp.omit i) ha (by simpa using u)
    (show 0 ≤ share p S from sum_nonneg fun a _ => (hp.omit a).1.le) b t h w
  have g := group_covariance hp hi (by linarith) (by linarith : 1 < 1+τ) c D
  have l := minor_mem (mass_mem (hp.omit i) (D i))
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (spread_nonneg t l.1))
  rw [sq_abs,mul_pow,sq_sqrt v]
  exact g.trans (mul_le_mul_of_nonneg_left (spread_sq t h l).1 v)

theorem two_sum (hp : Parameters p) (_ne : i ≠ j) (ha : 0 < α) (u : α ≤ p i) (v : α ≤ p j)
    (b : share p (One.rest i j) ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3)
    (w : 2*share p (One.rest i j) ≤ τ*α^2) (d : Avoid D) :
    let P := success p (One.rest i j) D
    let a := μ (1-p i) (D i)
    let z := μ (1-p j) (D j)
    (a+z-1)*P ≤ √(P*(1-P))*(spread τ (minor a)+spread τ (minor z)) := by
  have f : i ∉ One.rest i j := by simp [One.rest]
  have g : j ∉ One.rest i j := by simp [One.rest]
  have c := success_cover hp d (S := One.rest i j) (i := i) (j := j)
    (fun m => by by_cases a : m = i <;> by_cases y : m = j <;> simp [One.rest,a,y])
  have q := (abs_le.mp (covariance_bound hp f ha u b t h w D)).1
  have r' := (abs_le.mp (covariance_bound hp g ha v b t h w D)).1
  unfold covariance at q r'
  dsimp only
  linarith only [q,r',c]
end Critical.TwoRow
