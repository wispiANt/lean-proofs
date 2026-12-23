module

public import Harmonic.Normal

@[expose] public section
open Complex Metric Filter Set Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

def correction (t u p q v : ℂ) :=
  conj u / (1-t*u*conj u) * (v*p-q) -
    (3/2)*t*(p*conj u/(1-t*u*conj u))^2

def scaled (h : ℂ → ℂ) (M : ℝ) (z : ℂ) :=
  -(deriv (B h) z - B h z^2/2)/(M:ℂ)^2

variable {h g : ℂ → ℂ} {L M : ℝ}

theorem Normal.expansion (m : Normal h g L M) {z : ℂ} (hz : z ∈ D) :
    let u := rescale (dil h g)
    scaled h M z = correction ((M:ℂ)^2) (u z) (deriv u z) (deriv (deriv u) z) (B h z)
      - harmonicSchwarzian (mapping h g) z / (M:ℂ)^2 := by
  intro u
  have a := m.good.hh z hz
  have d := m.good.hd z hz
  have H := harmonicSchwarzian_add_conj_eq (f := mapping h g)
    (by rfl) a (m.good.hg z hz) d (m.good.hw z hz)
  rw [H]
  let w := dil h g
  let b := deriv w 0
  change scaled h M z = _ - (TauCeti.schwarzian h z +
    conj (w z)/(1-(‖w z‖:ℂ)^2)*(B h z*deriv w z-iteratedDeriv 2 w z) -
    3/2*(deriv w z*conj (w z)/(1-(‖w z‖:ℂ)^2))^2)/(M:ℂ)^2
  have hw : w = fun x => b*u x := by
    ext1 x
    exact (mul_div_cancel₀ _ m.ne).symm
  have hb : b*conj b = (M:ℂ)^2 := by rw [mul_conj, normSq_eq_norm_sq, ← ofReal_pow, m.d]
  have hw' : deriv w = fun x => b*deriv u x := by
    rw [hw]
    ext1 x
    rw [deriv_const_mul_field']
  have hw'' : iteratedDeriv 2 w z = b*deriv (deriv u) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hw', deriv_const_mul_field']
  have hn : (‖w z‖:ℂ)^2 = (M:ℂ)^2*u z*conj (u z) := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj, hw, map_mul, ← hb]
    ring
  have hD : 1-(M:ℂ)^2*u z*conj (u z) ≠ 0 := by
    rw [← hn, ← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (m.good.hw z hz)).ne'
  have hM : (M:ℂ) ≠ 0 := ofReal_ne_zero.mpr m.pos.ne'
  rw [hw'',hw',hn,hw,map_mul,TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub a d]
  unfold scaled correction B
  generalize 1 - (M:ℂ)^2*u z*conj (u z) = D' at hD ⊢
  field_simp
  rw [← hb]
  ring

theorem Normal.scaled_analytic (m : Normal h g L M) : AnalyticOnNhd ℂ (scaled h M) D :=
  fun z hz => ((m.ba.deriv z hz).sub (((m.ba z hz).pow 2).div analyticAt_const
    (by norm_num))).neg.div analyticAt_const (pow_ne_zero 2 (ofReal_ne_zero.mpr m.pos.ne'))

theorem Normal.error (m : Normal h g L M) {z : ℂ} (hz : z ∈ Ω) :
    ‖harmonicSchwarzian (mapping h g) z/(M:ℂ)^2‖ ≤ 4*(L/M^2) := by
  have H := weighted_bound (S := harmonicSchwarzian (mapping h g))
    (by norm_num : (2:ℝ)/3 < 1) m.b z (mem_ball_zero_iff.mp hz).le
  rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos m.pos, ← mul_div_assoc]
  norm_num at H
  have hl : 0 ≤ L := le_trans (by positivity) m.q
  exact div_le_div_of_nonneg_right (by linarith)
    (sq_nonneg _)

end Harmonic
