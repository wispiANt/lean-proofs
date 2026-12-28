module

public import Chord.RatioHalfJ

@[expose] public section

/-! Strict decrease of the J ratio as a function of the deficit. -/

open MeasureTheory Set Filter

namespace Chord

theorem halfJ_pos {d : ℕ} {a q v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (hi : a+q-1 < ((d+1 : ℕ) : ℝ)*a) :
    0 < halfJ d a q v := by
  let F (t : ℝ) := v*Real.exp ((a+q-1)*t)/(1+v*halfKernel a t)^(d+1)
  have hF (t : ℝ) (ht : t ∈ Ioi 0) : 0 < F t := by
    have h := halfKernel_nonneg a ht.le
    dsimp [F]
    positivity
  have hI : IntegrableOn F (Ioi 0) := integrableOn_halfKernel_power ha hv hi
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi 0 : Set ℝ), 0 < F t :=
    (ae_restrict_mem measurableSet_Ioi).mono hF
  have hne : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := by
    intro h
    have he := congrArg (fun P : Measure ℝ => P univ) h
    simp [Measure.restrict_apply] at he
  have h₀ : 0 ≤ ∫ t in Ioi 0, F t := integral_nonneg_of_ae (hpos.mono fun _ h => h.le)
  apply lt_of_le_of_ne h₀
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h => h.le) hI).mp he.symm
  have hbot := (hzero.and hpos).mono fun _ h => h.2.ne' h.1
  exact hne (by simpa only [eventually_false_iff_eq_bot,ae_eq_bot] using hbot)

theorem halfJ_strict_mono_q {d : ℕ} {a q r v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (hqr : q < r) (hi : a+r-1 < ((d+1 : ℕ) : ℝ)*a) :
    halfJ d a q v < halfJ d a r v := by
  have hI₁ : IntegrableOn (fun t => v*Real.exp ((a+q-1)*t)/(1+v*halfKernel a t)^(d+1)) (Ioi 0) :=
    integrableOn_halfKernel_power ha hv ((show a+q-1 < a+r-1 by linarith).trans hi)
  have hI₂ : IntegrableOn (fun t => v*Real.exp ((a+r-1)*t)/(1+v*halfKernel a t)^(d+1)) (Ioi 0) :=
    integrableOn_halfKernel_power ha hv hi
  have hpos (t : ℝ) (ht : t ∈ Ioi 0) :
      v*Real.exp ((a+q-1)*t)/(1+v*halfKernel a t)^(d+1) <
      v*Real.exp ((a+r-1)*t)/(1+v*halfKernel a t)^(d+1) := by
    have h := halfKernel_nonneg a ht.le
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_left _ hv
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_pos_right (by linarith) ht
  have hI : ∀ᵐ t ∂volume.restrict (Ioi 0 : Set ℝ),
      v*Real.exp ((a+q-1)*t)/(1+v*halfKernel a t)^(d+1) <
      v*Real.exp ((a+r-1)*t)/(1+v*halfKernel a t)^(d+1) :=
    (ae_restrict_mem measurableSet_Ioi).mono hpos
  have hn : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := by
    intro h
    have he := congrArg (fun P : Measure ℝ => P univ) h
    simp [Measure.restrict_apply] at he
  have he : 0 < ∫ t in Ioi (0 : ℝ),
      (v*Real.exp ((a+r-1)*t)/(1+v*halfKernel a t)^(d+1)-
        v*Real.exp ((a+q-1)*t)/(1+v*halfKernel a t)^(d+1)) := by
    have hp := hI.mono (fun _ h => sub_pos.mpr h)
    have hnon := hp.mono (fun _ h => h.le)
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
    intro h
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnon (hI₂.sub hI₁)).mp h.symm
    have hf := (hzero.and hp).mono (fun _ ht => ht.2.ne' ht.1)
    exact hn (by simpa only [eventually_false_iff_eq_bot,ae_eq_bot] using hf)
  rw [integral_sub hI₂ hI₁] at he
  exact sub_pos.mp he

theorem J_ratio_strict_antitone_deficit {d : ℕ} {m δ ε v : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hv : 0 < v) (hδε : δ < ε)
    (hplus : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hminus : m+ε-1 < ((d+1 : ℕ) : ℝ)*m) :
    halfJ d (1-m) (1-ε) v/halfJ d m ε v < halfJ d (1-m) (1-δ) v/halfJ d m δ v := by
  have p := halfJ_strict_mono_q (d := d) (sub_nonneg.mpr hm₁.le) hv
    (sub_lt_sub_left hδε 1) hplus
  have q := halfJ_strict_mono_q (d := d) hm₀.le hv hδε hminus
  have h₀ := halfJ_pos (d := d) hm₀.le hv
    ((show m+δ-1 < m+ε-1 by linarith).trans hminus)
  have h₁ := halfJ_pos (d := d) (sub_nonneg.mpr hm₁.le) hv hplus
  exact (div_lt_div_of_pos_right p (h₀.trans q)).trans_le
    (div_le_div_of_nonneg_left h₁.le h₀ q.le)

end Chord
