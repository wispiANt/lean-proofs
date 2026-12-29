module
public import Critical.Gap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
open Real
noncomputable section
namespace Critical

def logOdds (x : ℝ) := log (x/(1-x))
def logistic (x : ℝ) := exp x / (1 + exp x)

def chord (L v : ℝ) := if L = 0 then v else (exp (L*v)-1)/(exp L-1)

theorem chord_strictMono (L : ℝ) : StrictMono (chord L) := by
  intro a b hab
  rcases lt_trichotomy L 0 with h | h | h
  · simp only [chord, ite_eq_right h.ne]
    exact div_lt_div_of_neg_of_lt (sub_neg.mpr (exp_lt_one_iff.mpr h))
      (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab h)) _)
  · simp [h, chord, hab]
  · simp only [chord, ite_eq_right h.ne']
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab h)) _)
      (sub_pos.mpr (one_lt_exp_iff.mpr h))

def intercept (b L s : ℝ) := 1-b+b*exp (L*s)

theorem intercept_pos {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (L s : ℝ) :
    0 < intercept b L s := add_pos (sub_pos.mpr hb.2) (mul_pos hb.1 (exp_pos _))

def pooled (b q h : ℝ) :=
  ∫ s : ℝ in 0..h, logistic ((1-s)*logOdds b + s*logOdds q)

theorem exp_logOdds {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    exp (logOdds b) = b/(1-b) := exp_log (div_pos hb.1 (sub_pos.mpr hb.2))

theorem pooled_exp {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (q h : ℝ) :
    exp ((logOdds q - logOdds b) * pooled b q h) =
      intercept b (logOdds q - logOdds b) h := by
  let L := logOdds q - logOdds b
  let f := fun s => logistic ((1-s)*logOdds b + s*logOdds q)
  have hf : Continuous f := by
    unfold f logistic
    apply Continuous.div <;> first | fun_prop | intro x; positivity
  have der (s : ℝ) (_ : s ∈ Set.uIcc 0 h) :
      HasDerivAt (fun x => log (intercept b L x)) (L*f s) s := by
    have d := ((((hasDerivAt_id' s).const_mul L).exp.const_mul b).const_add (1-b)).log
      (intercept_pos hb L s).ne'
    convert d using 1 <;> try rfl
    dsimp [f, logistic]
    rw [show (1-s)*logOdds b + s*logOdds q = logOdds b + L*s by unfold L; ring,
      exp_add, exp_logOdds hb]
    have h₀ := sub_pos.mpr hb.2
    have h₁ := hb.1
    field_simp
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (((continuous_const (y := L)).mul hf).intervalIntegrable 0 h)
  rw [intervalIntegral.integral_const_mul] at e
  change exp (L * ∫ x in (0 : ℝ)..h, f x) = _
  rw [e, show intercept b L 0 = 1 by simp [intercept], log_one, sub_zero,
    exp_log (intercept_pos hb L h)]

theorem pooled_chord {b q : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (h : ℝ) :
    let L := logOdds q - logOdds b
    let D := pooled b q h
    (1-q)*chord L (1-D) + q*chord L (h-D) = 1-q := by
  intro L D
  by_cases hz : L = 0
  · have he : logOdds q = logOdds b := sub_eq_zero.mp hz
    have hd : D = h*q := by
      have hc (x : ℝ) : logistic ((1-x)*logOdds b+x*logOdds q) = q := by
        rw [← he, show (1-x)*logOdds q+x*logOdds q = logOdds q by ring,
          logistic, exp_logOdds hq]
        have h₀ := sub_pos.mpr hq.2
        have h₁ := hq.1
        field_simp
        ring
      simp [D, pooled, hc]
    simp only [chord, hz, hd, ite_true]
    ring
  have he : (1-q)*exp L*b = q*(1-b) := by
    unfold L
    rw [exp_sub, exp_logOdds hb, exp_logOdds hq]
    have h₀ := sub_pos.mpr hb.2
    have h₁ := hb.1
    have h₂ := sub_pos.mpr hq.2
    field_simp
  have hd : exp (L*D) = 1-b+b*exp (L*h) := pooled_exp hb q h
  have aux : (1-q)*exp L + q*exp (L*h) = ((1-q)*exp L+q)*exp (L*D) := by
    rw [hd]
    linear_combination (1-exp (L*h))*he
  have hn : exp L - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hz (exp_injective (e.trans exp_zero.symm)))
  simp only [chord, ite_eq_right hz, mul_sub, mul_one, exp_sub]
  field_simp
  linear_combination aux

/-- Strict pooling from the normalized Pascal identity and the two gap estimates. -/
theorem pool_of_gap {b q h d : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (B : ℝ → ℝ)
    (hd : 0 < d) (hdh : d < h) (hh : h ≤ 1)
    (pascal : (1-q)*B (1-d) + q*B (h-d) = 1-q)
    (gap : ∀ v ∈ Set.Ioo (0 : ℝ) 1, B v < chord (logOdds q - logOdds b) v) :
    d < pooled b q h := by
  by_contra! hle
  have lt (v : ℝ) (hv : v-d ∈ Set.Ioo (0 : ℝ) 1) :
      B (v-d) < chord (logOdds q - logOdds b) (v-pooled b q h) :=
    (gap _ hv).trans_le ((chord_strictMono _).monotone (sub_le_sub_left hle _))
  have e := add_lt_add (mul_lt_mul_of_pos_left (lt 1 ⟨by linarith, by linarith⟩)
    (sub_pos.mpr hq.2)) (mul_lt_mul_of_pos_left (lt h ⟨by linarith, by linarith⟩) hq.1)
  exact e.ne (pascal.trans (pooled_chord hb hq h).symm)

end Critical
