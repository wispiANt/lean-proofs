module

public import FixedProof.Critical.RectMono
public import FixedProof.Critical.Cdf
public import FixedProof.Critical.GammaRatio

@[expose] public section

/-! The derivative `rate q M z` of `cdf q M` is positive, and the ratio bound for it. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Critical
noncomputable section
variable {q M z τ : ℝ}

def rate (q M z : ℝ) : ℝ := deriv (cdf q M) z

theorem hasRate (hq : 0 < q) (hq1 : q < 1) (h0 : -1 < z) (h1 : z < M) :
    HasDerivAt (cdf q M) (rate q M z) z := (cdf_diff hq hq1 h0 h1).hasDerivAt

/-- `Γ(z+1) Γ(M-z-h) / Γ(M+1)`. -/
def coef (M z h : ℝ) : ℝ := Real.Gamma (z+1) * Real.Gamma (M-z-h) / Real.Gamma (M+1)

theorem rect_eq (hq : 0 < q) (hq1 : q < 1) {h : ℝ} (h0 : -1 < z) (hh : 0 < h) (h1 : h < M-z) :
    0 ≤ cdf q M (z+h) - cdf q M z ∧ rect q (z+1) (M-z-h) h =
      ENNReal.ofReal (coef M z h * Real.Gamma h * (cdf q M (z+h) - cdf q M z)) := by
  have ha : 0 < z+1 := by linarith
  have hb : 0 < M-z-h := by linarith
  have s := split_rect hq hq1 ha hb hh
  have gh := Real.Gamma_pos_of_pos hh
  have e1 : beta (z+1+h) (M-z-h) * beta (z+1) h = coef M z h * Real.Gamma h := by
    unfold beta coef
    have := (Real.Gamma_pos_of_pos (show 0 < z+1+h by linarith)).ne'
    rw [show z+1+h+(M-z-h) = M+1 by ring]; field_simp
  have e2 : beta (z+1) (M-z-h+h) * beta (M-z-h) h = coef M z h * Real.Gamma h := by
    unfold beta coef
    have := (Real.Gamma_pos_of_pos (show 0 < M-z-h+h by linarith)).ne'
    rw [show z+1+(M-z-h+h) = M+1 by ring]; field_simp
  have f1 : inc q (z+1+h) (M-z-h) * beta (z+1) h = coef M z h * Real.Gamma h * cdf q M (z+h) := by
    have b := (beta_pos (show 0 < z+1+h by linarith) hb).ne'
    rw [← e1, cdf, reg, show z+h+1 = z+1+h by ring, show M-(z+h) = M-z-h by ring]; field_simp
  have f2 : inc q (z+1) (M-z-h+h) * beta (M-z-h) h = coef M z h * Real.Gamma h * cdf q M z := by
    have b := (beta_pos ha (show 0 < M-z-h+h by linarith)).ne'
    rw [← e2, cdf, reg, show M-z-h+h = M-z by ring] at *; field_simp
  have cp : 0 < coef M z h * Real.Gamma h := by
    unfold coef
    have := Real.Gamma_pos_of_pos ha
    have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos (show 0 < M+1 by linarith)
    positivity
  rw [f1,f2] at s
  have c0 := (cdf_pos hq hq1 h0 (show z < M by linarith)).le
  have fin : rect q (z+1) (M-z-h) h ≠ ⊤ := fun ht => by
    rw [ht, add_top] at s; exact ENNReal.ofReal_ne_top s
  have le : coef M z h * Real.Gamma h * cdf q M z ≤ coef M z h * Real.Gamma h * cdf q M (z+h) := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg cp.le (cdf_pos hq hq1 (by linarith) (by linarith)).le)).mp ?_
    rw [s]; exact le_self_add
  refine ⟨sub_nonneg.mpr (le_of_mul_le_mul_left le cp), ?_⟩
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg cp.le c0), s, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

theorem slope_lim (hq : 0 < q) (hq1 : q < 1) (h0 : -1 < z) (h1 : z < M) :
    Tendsto (fun h => h⁻¹ * (cdf q M (z+h) - cdf q M z)) (𝓝[>] 0) (𝓝 (rate q M z)) := by
  simpa using (hasRate hq hq1 h0 h1).tendsto_slope_zero_right

theorem coef_lim (h1 : z < M) : Tendsto (coef M z) (𝓝[>] 0) (𝓝 (coef M z 0)) := by
  have hb : 0 < M-z := by linarith
  have g : ContinuousAt Real.Gamma (M-z-0) :=
    (Real.differentiableAt_Gamma fun m => by have : (0:ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt
  have : ContinuousAt (coef M z) 0 := by
    unfold coef
    exact (continuousAt_const.mul (ContinuousAt.comp (g := Real.Gamma) (f := fun h => M-z-h) g (by fun_prop))).div_const _
  exact this.tendsto.mono_left nhdsWithin_le_nhds

theorem pow_lim {p : ℝ} (hp : 0 < p) (c : ℝ) : Tendsto (fun h : ℝ => p^(c-h)) (𝓝[>] 0) (𝓝 (p^c)) := by
  have : ContinuousAt (fun h : ℝ => p^(c-h)) 0 :=
    ContinuousAt.rpow continuousAt_const (by fun_prop) (.inl hp.ne')
  simpa using this.tendsto.mono_left nhdsWithin_le_nhds

theorem coef_pos (h0 : -1 < z) (h1 : z < M) : 0 < coef M z 0 := by
  unfold coef
  have := Real.Gamma_pos_of_pos (show 0 < z+1 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < M-z-0 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < M+1 by linarith)
  positivity

theorem rate_pos (hq : 0 < q) (hq1 : q < 1) (h0 : -1 < z) (h1 : z < M) : 0 < rate q M z := by
  have ha : 0 < z+1 := by linarith
  have hb : 0 < M-z := by linarith
  have hp : 0 < 1-q := by linarith
  have c0 := coef_pos h0 h1
  have key : q^(z+1)/(z+1) * ((1-q)^(M-z)/(M-z)) ≤ coef M z 0 * rate q M z := by
    have l1 : Tendsto (fun h => q^(z+1)/(z+1) * ((1-q)^(M-z-h)/(M-z-h))) (𝓝[>] 0)
        (𝓝 (q^(z+1)/(z+1) * ((1-q)^(M-z)/(M-z)))) := by
      refine ((pow_lim hp (M-z)).div ?_ hb.ne').const_mul _
      have : ContinuousAt (fun h : ℝ => M-z-h) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun h => coef M z h * Real.Gamma (h+1) * (h⁻¹ * (cdf q M (z+h) - cdf q M z))) (𝓝[>] 0)
        (𝓝 (coef M z 0 * 1 * rate q M z)) := by
      refine ((coef_lim h1).mul ?_).mul (slope_lim hq hq1 h0 h1)
      have g : ContinuousAt Real.Gamma (0+1) :=
        (Real.differentiableAt_Gamma fun m => by have : (0:ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt
      have : ContinuousAt (fun h : ℝ => Real.Gamma (h+1)) 0 :=
        ContinuousAt.comp (g := Real.Gamma) (f := fun h => h+1) g (by fun_prop)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_one] at l2
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min 1 (M-z) from lt_min one_pos hb)] with h hh
    have h2 : h < M-z := hh.2.trans_le (min_le_right _ _)
    obtain ⟨d,e⟩ := rect_eq hq hq1 h0 hh.1 h2
    have r := rect_lower hq hq1 ha (show 0 < M-z-h by linarith) (hh.2.trans_le (min_le_left _ _)).le
    rw [e] at r
    have g := Real.Gamma_pos_of_pos hh.1
    have cp : 0 ≤ coef M z h := by
      unfold coef
      have := Real.Gamma_pos_of_pos ha
      have := Real.Gamma_pos_of_pos (show 0 < M-z-h by linarith)
      have := Real.Gamma_pos_of_pos (show 0 < M+1 by linarith)
      positivity
    have r' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg cp g.le) d)).mp r
    refine r'.trans_eq ?_
    have := hh.1.ne'
    rw [Real.Gamma_add_one this]; field_simp
  have : 0 < q^(z+1)/(z+1) * ((1-q)^(M-z)/(M-z)) := by positivity
  exact pos_of_mul_pos_right (this.trans_le key) c0.le

/-- Lemma 8 in integrated form. -/
theorem rate_gamma (hq : 0 < q) (hq1 : q < 1) (h0 : 0 ≤ τ) (hz : -1 < z-τ) (h1 : z < M) :
    (z-τ+1)/q^(z-τ+1)/(1-q)^(M-(z-τ)) * (coef M (z-τ) 0 * rate q M (z-τ)) ≤
      (z+1)/q^(z+1)/(1-q)^(M-z) * (coef M z 0 * rate q M z) := by
  have hp : 0 < 1-q := by linarith
  have lim {y : ℝ} (hy : -1 < y) (hy1 : y < M) :
      Tendsto (fun h => (y+1)/q^(y+1)/(1-q)^(M-y-h) * (coef M y h * (h⁻¹ * (cdf q M (y+h) - cdf q M y)))) (𝓝[>] 0)
        (𝓝 ((y+1)/q^(y+1)/(1-q)^(M-y) * (coef M y 0 * rate q M y))) :=
    (tendsto_const_nhds.div (pow_lim hp (M-y)) (Real.rpow_pos_of_pos hp _).ne').mul
      ((coef_lim hy1).mul (slope_lim hq hq1 hy hy1))
  refine le_of_tendsto_of_tendsto (lim hz (by linarith)) (lim (by linarith) h1) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min 1 (M-z) from lt_min one_pos (by linarith))] with h hh
  have h2 : h < M-z := hh.2.trans_le (min_le_right _ _)
  obtain ⟨d,e⟩ := rect_eq hq hq1 (show -1 < z by linarith) hh.1 h2
  obtain ⟨d',e'⟩ := rect_eq hq hq1 hz hh.1 (show h < M-(z-τ) by linarith)
  have r := rect_mono hq hq1 (show 0 < z-τ+1 by linarith) (show z-τ+1 ≤ z+1 by linarith)
    (show M-z-h ≤ M-(z-τ)-h by linarith) (hh.2.trans_le (min_le_left _ _)).le
  have g := Real.Gamma_pos_of_pos hh.1
  have hz1 : 0 < z+1 := by linarith
  have cp : 0 ≤ coef M z h := by
    unfold coef
    have := Real.Gamma_pos_of_pos hz1
    have := Real.Gamma_pos_of_pos (show 0 < M-z-h by linarith)
    have := Real.Gamma_pos_of_pos (show 0 < M+1 by linarith)
    positivity
  rw [e,e', ← ENNReal.ofReal_mul (by have := hz; have : 0 < z-τ+1 := by linarith
                                     positivity), ← ENNReal.ofReal_mul (by positivity)] at r
  have r' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg cp g.le) d))).mp r
  have k : 0 < Real.Gamma h * h := mul_pos g hh.1
  refine le_of_mul_le_mul_right ?_ k
  have := hh.1.ne'
  calc _ = _ := by field_simp
    _ ≤ _ := r'
    _ = _ := by field_simp

/-- **Ratio bound.** With `a = z+1`, `b = M-z`: `f(z)/f(z-τ) ≥ (q (b+τ-1) / (p (a + 2(1-τ)/3)))^τ`. -/
theorem ratio_bound (hq : 0 < q) (hq1 : q < 1) (h0 : 0 ≤ τ) (hτ : τ ≤ 1) (hz0 : 0 ≤ z) (hz : -1 < z-τ)
    (h1 : z + 1 - τ < M) :
    (q*(M-z+τ-1))^τ * rate q M (z-τ) ≤ ((1-q)*(z+1+2/3*(1-τ)))^τ * rate q M z := by
  have hp : 0 < 1-q := by linarith
  have hM : 0 < M+1 := by linarith
  have hzM : z < M := by linarith
  have ha : 0 < z-τ+1 := by linarith
  have ha' : 0 < z+1 := by linarith
  have hb : 0 < M-z := by linarith
  have hb' : 0 < M-z+τ := by linarith
  have hb1 : 0 < M-z+τ-1 := by linarith
  have k := rate_gamma hq hq1 h0 hz hzM
  have g1 := gamma_lower (x := M-z) (τ := τ) (by linarith) h0 hτ
  have g2 := gamma_sharp (x := z-τ+2) (τ := τ) h0 hτ (by linarith)
  rw [show z-τ+2+τ = z+1+1 by ring, show z-τ+2-(1-τ)/3 = z+1+2/3*(1-τ) by ring, show z-τ+2 = z-τ+1+1 by ring,
    Real.Gamma_add_one ha'.ne', Real.Gamma_add_one ha.ne'] at g2
  unfold coef at k
  rw [sub_zero, sub_zero, show M-(z-τ) = M-z+τ by ring, show z+1 = z-τ+1+τ by ring, Real.rpow_add hq (z-τ+1),
    Real.rpow_add hp (M-z), ← show z+1 = z-τ+1+τ by ring] at k
  have r1 := rate_pos hq hq1 hz (show z-τ < M by linarith)
  have r2 := rate_pos hq hq1 (show -1 < z by linarith) hzM
  have G0 := Real.Gamma_pos_of_pos hM
  have G1 := Real.Gamma_pos_of_pos ha
  have G2 := Real.Gamma_pos_of_pos ha'
  have G3 := Real.Gamma_pos_of_pos hb
  have G4 := Real.Gamma_pos_of_pos hb'
  have P1 := Real.rpow_pos_of_pos hq (z-τ+1)
  have P2 := Real.rpow_pos_of_pos hp (M-z)
  have P3 := Real.rpow_pos_of_pos hq τ
  have P4 := Real.rpow_pos_of_pos hp τ
  have P5 := Real.rpow_pos_of_pos hb1 τ
  have P6 := Real.rpow_pos_of_pos (show 0 < z+1+2/3*(1-τ) by linarith) τ
  rw [Real.mul_rpow hq.le hb1.le, Real.mul_rpow hp.le (by linarith)]
  -- clear the common factors
  have k' : q^τ * ((z-τ+1) * Real.Gamma (z-τ+1)) * Real.Gamma (M-z+τ) * rate q M (z-τ) ≤
      (1-q)^τ * ((z+1) * Real.Gamma (z+1)) * Real.Gamma (M-z) * rate q M z := by
    have c : 0 < 1/(q^(z-τ+1) * q^τ * ((1-q)^(M-z) * (1-q)^τ) * Real.Gamma (M+1)) := by positivity
    refine le_of_mul_le_mul_right ?_ c
    calc _ = _ := by field_simp
      _ ≤ _ := k
      _ = _ := by field_simp
  have c : 0 < ((z-τ+1) * Real.Gamma (z-τ+1)) * Real.Gamma (M-z) := by positivity
  refine le_of_mul_le_mul_right ?_ c
  calc q^τ * (M-z+τ-1)^τ * rate q M (z-τ) * (((z-τ+1) * Real.Gamma (z-τ+1)) * Real.Gamma (M-z))
      = q^τ * ((z-τ+1) * Real.Gamma (z-τ+1)) * ((M-z+τ-1)^τ * Real.Gamma (M-z)) * rate q M (z-τ) := by ring
    _ ≤ q^τ * ((z-τ+1) * Real.Gamma (z-τ+1)) * Real.Gamma (M-z+τ) * rate q M (z-τ) := by gcongr
    _ ≤ _ := k'
    _ ≤ (1-q)^τ * ((z+1+2/3*(1-τ))^τ * ((z-τ+1) * Real.Gamma (z-τ+1))) * Real.Gamma (M-z) * rate q M z := by gcongr
    _ = _ := by ring

theorem cdf_strict (hq : 0 < q) (hq1 : q < 1) : StrictMonoOn (cdf q M) (Ioo (-1) M) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (cdf_diff hq hq1 hx.1 hx.2).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  exact rate_pos hq hq1 hx.1 hx.2
end
end Critical
