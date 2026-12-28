module

public import Chord.ChordKernelRatioBounds
public import Chord.ChordCurveTail
public import Chord.ChordCurveMomentsIdentity
public import Chord.ChordCurveAverage

@[expose] public section

/-! Bounds for the boundary terms and integrands in the half-line
integration-by-parts identities. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem abs_argument_div_exp_sub_one_le (pos : Bool) {a : ℝ} (ha : 0 < a) :
    a/|Real.exp (if pos then a else -a)-1| ≤ 1+a := by
  have h := Real.add_one_le_exp a
  cases pos
  · simp only [Bool.false_eq_true,ite_false]
    have hY : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
    rw [abs_sub_comm,abs_of_pos hY]
    apply (div_le_iff₀ hY).mpr
    have he : (1+a)*Real.exp (-a) ≤ 1 := by
      have h' := mul_le_mul_of_nonneg_right (show 1+a ≤ Real.exp a by linarith only [h])
        (Real.exp_pos (-a)).le
      simpa only [← Real.exp_add,add_neg_cancel,Real.exp_zero] using h'
    nlinarith only [he]
  · simp only [ite_true]
    have hY : 0 < Real.exp a-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
    rw [abs_of_pos hY]
    have hsmall : a/(Real.exp a-1) ≤ 1 := by
      apply (div_le_iff₀ hY).mpr
      linarith only [h]
    exact hsmall.trans (by linarith only [ha])

theorem curveJ_abs_le_linear (pos : Bool) {m δ a : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) :
    |curveJ m δ (if pos then a else -a)| ≤ 1+(1+|δ|)*a := by
  let s := if pos then a else -a
  have hρ : |kernelRatio m s| ≤ a := (kernelRatio_halfLine_bounds pos hm ha).1
  have hExp := abs_argument_div_exp_sub_one_le pos ha
  unfold curveJ
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans ?_
  rw [abs_div,abs_one,mul_add]
  have h₁ := mul_le_mul_of_nonneg_right hρ (abs_nonneg δ)
  have h₂ := mul_le_mul_of_nonneg_right hρ (show 0 ≤ 1/|Real.exp s-1| from
    div_nonneg zero_le_one (abs_nonneg _))
  change a/|Real.exp s-1| ≤ 1+a at hExp
  change |kernelRatio m s| *|δ|+|kernelRatio m s| *(1/|Real.exp s-1|) ≤ 1+(1+|δ|)*a
  simp only [mul_one_div] at h₂ ⊢
  exact (add_le_add h₁ (h₂.trans hExp)).trans_eq (by ring)

theorem curveW_nonneg_le_dimension {d : ℕ} (hd : 0 < d) (m s : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ curveW d m V s ∧ curveW d m V s ≤ (d : ℝ)+1 := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN := curveDenominator_pos d m s hV
  have hg := g_nonneg m s
  unfold curveW curveTau
  rw [← mul_div_assoc]
  refine ⟨by positivity,(div_le_iff₀ hN).mpr ?_⟩
  have he : (1+1/(d : ℝ))*V*g m s = ((d : ℝ)+1)*(V/(d : ℝ)*g m s) := by
    field_simp [hd'.ne']
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold curveDenominator
  linarith

theorem kernelRatio_continuousWithinAt_origin (pos : Bool) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (fun a => kernelRatio m (if pos then a else -a)) (Ici (0 : ℝ)) 0 := by
  have h0 : kernelRatio m 0 = 0 := by simp [kernelRatio,g]
  have hR (a : ℝ) (ha : a ∈ Ici (0 : ℝ)) :
      |kernelRatio m (if pos then a else -a)| ≤ a := by
    rcases (mem_Ici.mp ha).eq_or_lt with h | h
    · subst a
      cases pos <;> simp [h0]
    · exact (kernelRatio_halfLine_bounds pos hm h).1
  rw [ContinuousWithinAt]
  have hAt : (if pos then (0 : ℝ) else -0) = 0 := by cases pos <;> simp
  rw [hAt,h0]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun a : ℝ => -a) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) by
      have h : ContinuousWithinAt (fun a : ℝ => -a) (Ici 0) 0 :=
        continuous_neg.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt,neg_zero] using h)
    (show Tendsto (fun a : ℝ => a) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (abs_le.mp (hR a ha)).1
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (abs_le.mp (hR a ha)).2

end Chord.AnalyticKernel
