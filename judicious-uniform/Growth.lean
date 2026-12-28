module

public import ClockData
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open Real Set
noncomputable section
namespace TwoColours.ClockData

/-- Differentiating the scaled budget once suffices for all four
clock branches. P denotes v times the right derivative of φ. -/
lemma growth_formula {r : ℕ} (hr : 1 ≤ r) {v h' P m : ℝ} {h τ : ℝ → ℝ}
    (hv : 0 < v) (hh : 0 < h v)
    (hd : HasDerivWithinAt h h' (Ioi v) v)
    (ht' : HasDerivWithinAt τ (-(P/v)*τ v) (Ioi v) v)
    (hm : m = r + P - (↑(r-1:ℕ):ℝ)*v*h'/h v) :
    let B := fun x => x^r / (τ x*h x^(r-1))
    HasDerivWithinAt (fun x => -(1/B x)) (m*(1/B v)/v) (Ioi v) v := by
  intro B
  have e : (fun x => -(1/B x)) = fun x => -(τ x*h x^(r-1)/x^r) := by
    funext x
    rw [one_div]
    unfold B
    rw [inv_div]
  rw [e,one_div]
  unfold B
  rw [inv_div]
  have hi := hasDerivWithinAt_id v (Ioi v)
  refine (((ht'.mul (hd.pow (r-1))).div (hi.pow r) (pow_ne_zero r hv.ne')).neg).congr_deriv ?_
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq,hm]
  have he : v^(r-1) = v^r/v := by rw [pow_sub₀ v hv.ne' hr,pow_one,div_eq_mul_inv]
  by_cases hr' : r = 1
  · subst r
    norm_num
    field_simp
    ring
  have hh' : h v^(r-1-1) = h v^(r-1)/h v := by
    rw [pow_sub₀ _ hh.ne' (show 1 ≤ r-1 by omega),pow_one,div_eq_mul_inv]
  rw [he,hh']
  field_simp
  ring

lemma budget_deriv {φ : ℝ → ℝ} {v P : ℝ} (h : HasDerivWithinAt φ (P/v) (Ioi v) v) :
    HasDerivWithinAt (fun x => exp (-φ x)) (-(P/v)*exp (-φ v)) (Ioi v) v := by
  exact h.neg.exp.congr_deriv (mul_comm _ _)

lemma left_growth {r : ℕ} (hr : 1 ≤ r) (v δ P : ℝ) (hh : 0 < v+(1-v)*δ) :
    1+(↑(r-1:ℕ):ℝ)*δ/(v+(1-v)*δ)+P =
      r+P-(↑(r-1:ℕ):ℝ)*v*(1-δ)/(v+(1-v)*δ) := by
  rw [Nat.cast_sub hr,Nat.cast_one]
  simp only [div_eq_mul_inv]
  linear_combination ((r:ℝ)-1) * mul_inv_cancel₀ hh.ne'

lemma strip_growth {r : ℕ} (hr : 2 ≤ r) {v h : ℝ} (hv : 0 < v) (hh : 0 < h)
    (P M : ℝ) :
    1+M = r+P-(↑(r-1:ℕ):ℝ)*v*(h/v*(1+(P-M)/(↑(r-1:ℕ):ℝ)))/h := by
  have hn : (0:ℝ) < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  ring

def strip (n : ℕ) (Z φ : ℝ → ℝ) (x : ℝ) :=
  x * exp ((Z x+φ x)/n)

lemma strip_deriv (n : ℕ) {Z φ : ℝ → ℝ} {v M P : ℝ} (hv : 0 < v)
    (hz : HasDerivWithinAt Z (-M/v) (Ioi v) v)
    (hp : HasDerivWithinAt φ (P/v) (Ioi v) v) :
    HasDerivWithinAt (strip n Z φ) (strip n Z φ v / v * (1+(P-M)/n)) (Ioi v) v := by
  refine ((hasDerivWithinAt_id v (Ioi v)).mul (((hz.add hp).div_const n).exp)).congr_deriv ?_
  simp only [strip,id_eq,Pi.add_apply]
  field_simp
  ring

lemma strip_upper {n : ℕ} (Z φ : ℝ → ℝ) {v M P : ℝ} (hv : 0 < v) :
    strip n Z φ v / v * (1+(P-M)/n)*(1-v) ≤ 1-strip n Z φ v ↔
    1-exp (-((Z v+φ v)/n)) ≤ (1-v)*(M-P)/n := by
  unfold strip
  rw [mul_div_cancel_left₀ _ hv.ne',exp_neg]
  generalize ht : exp ((Z v+φ v)/n) = t
  have ht' : 0 < t := ht ▸ exp_pos _
  conv_rhs => rw [← mul_le_mul_iff_right₀ ht',mul_sub,mul_inv_cancel₀ ht'.ne']
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith only [h]

lemma right_growth {r : ℕ} (hr : 1 ≤ r) {v : ℝ} (hv : 0 < v) (P : ℝ) :
    1+P = r+P-(↑(r-1:ℕ):ℝ)*v*1/v := by
  rw [Nat.cast_sub hr,Nat.cast_one,mul_one,mul_div_cancel_right₀ _ hv.ne']
  ring

/-- Build a clock directly from the log-budget and the derivative
table, without assuming any monotonicity or smoothness of B. -/
def fromLog {r : ℕ} (hr : 1 ≤ r) (h φ dh P m : ℝ → ℝ)
    (hc : ContinuousOn h (Icc 0 1)) (pc : ContinuousOn φ (Ico 0 1))
    (h0 : 0 < h 0) (h1 : h 1 = 1)
    (hn : ∀ v ∈ Ico (0:ℝ) 1, 0 ≤ φ v)
    (hd : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt h (dh v) (Ioi v) v)
    (pd : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt φ (P v/v) (Ioi v) v)
    (speed : ∀ v ∈ Ioo (0:ℝ) 1, 0 < dh v)
    (growth : ∀ v ∈ Ioo (0:ℝ) 1, 0 < m v)
    (above : ∀ v ∈ Ioo (0:ℝ) 1, v ≤ h v)
    (upper : ∀ v ∈ Ioo (0:ℝ) 1, dh v*(1-v) ≤ 1-h v)
    (table : ∀ v ∈ Ioo (0:ℝ) 1, m v = r+P v-(↑(r-1:ℕ):ℝ)*v*dh v/h v) :
    ClockData r where
  h := h
  τ := fun x => exp (-φ x)
  dh := dh
  m := m
  hc := hc
  tc := continuous_exp.comp_continuousOn pc.neg
  h0 := h0
  h1 := h1
  budget v hv := ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (hn v hv))⟩
  slope := hd
  speed := speed
  growth := growth
  above := above
  upper := upper
  beta v hv := growth_formula hr hv.1 (hv.1.trans_le (above v hv))
    (hd v hv) (budget_deriv (pd v hv)) (table v hv)

end TwoColours.ClockData
