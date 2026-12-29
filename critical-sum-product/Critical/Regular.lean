module
public import Critical.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Set Topology
noncomputable section
namespace Critical

theorem pdf_partition {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x : ℝ) :
    (u+v)*betaPDFReal u v x =
      u*betaPDFReal (u+1) v x + v*betaPDFReal u (v+1) x := by
  rcases hu.eq_or_lt with e|a
  · simp [← e,pdf_left_zero]
  rcases hv.eq_or_lt with e|b
  · simp [← e,pdf_right_zero]
  by_cases hx : 0 < x ∧ x < 1
  · have A := Gamma_pos_of_pos a
    have B := Gamma_pos_of_pos b
    have C := Gamma_pos_of_pos (add_pos a b)
    have X := hx.1
    have Y := sub_pos.mpr hx.2
    simp only [betaPDFReal, ite_eq_left hx, beta, add_sub_cancel_right,
      show u+1+v = u+v+1 by ring, show u+(v+1) = u+v+1 by ring,
      Gamma_add_one a.ne', Gamma_add_one b.ne', Gamma_add_one (add_pos a b).ne',
      rpow_sub_one X.ne', rpow_sub_one Y.ne']
    field_simp
    ring
  simp [betaPDFReal,hx]

theorem tail_partition {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (q : ℝ) :
    (u+v)*betaTail u v q = u*betaTail (u+1) v q + v*betaTail u (v+1) q := by
  have a := ((pdf_integrable (show 0 ≤ u+1 by linarith) hv).intervalIntegrable
    (a := q) (b := 1)).const_mul u
  have b := ((pdf_integrable hu (show 0 ≤ v+1 by linarith)).intervalIntegrable
    (a := q) (b := 1)).const_mul v
  have e := congrArg (fun f : ℝ → ℝ => ∫ x in q..1, f x) (funext (pdf_partition hu hv))
  rw [intervalIntegral.integral_add a b, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e
  simp only [betaTail, ite_eq_right (show v+1 ≠ 0 by linarith), zero_add]
  split
  · rename_i h; subst v; simp [pdf_right_zero]
  · simpa using e

/-- Both powers in the remaining integrand are nonnegative even at the endpoints. -/
theorem tail_regular {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaTail u v q = betaTail (u+1) (v+1) q + (q-v/(u+v))*atom u v q := by
  apply mul_left_cancel₀ hs.ne'
  have e := beta_affine hu hv hq 0
  have f := beta_affine hu hv hq 1
  rw [mul_add, ← mul_assoc, mul_sub, mul_div_cancel₀ _ hs.ne']
  linear_combination tail_partition hu hv q - u*e - v*f

theorem tail_shifted {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaTail (u+1) (v+1) q = (u+v+1)*factor u v * ∫ x in q..1, x^u * (1-x)^v := by
  rw [betaTail, ite_eq_right (show v+1 ≠ 0 by linarith), zero_add, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hq.2.le, intervalIntegral.integral_of_le hq.2.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [pdf_parent hu hv ⟨hq.1.trans hx.1,hx.2⟩, atom]
  ring

private theorem shape_integral_cont (n : ℕ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun y : ℝ => ∫ x in q..1, x^(y+1) * (1-x)^((n : ℝ)-y))
      (Icc (-1 : ℝ) n) := by
  intro y hy
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun _ => Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hq.2.le] at hx
    have a := (hq.1.trans hx.1).le
    have b := sub_nonneg.mpr hx.2
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (rpow_nonneg b _) (rpow_le_one a hx.2 (by linarith [hz.1]))).trans
      (rpow_le_one b (by linarith) (sub_nonneg.mpr hz.2))
  · exact intervalIntegrable_const
  · filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 from by simp [ae_iff]] with x hx
    intro h
    rw [uIoc_of_le hq.2.le] at h
    have a := hq.1.trans h.1
    have b := sub_pos.mpr (lt_of_le_of_ne h.2 hx)
    exact (ContinuousAt.continuousWithinAt (f := fun z : ℝ => x^(z+1) * (1-x)^((n : ℝ)-z))
      (by fun_prop (disch := positivity)) : ContinuousWithinAt _ (Icc (-1 : ℝ) n) y)

theorem F_continuous (n : ℕ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (F n q) (Icc (-1 : ℝ) n) := by
  let u := fun y : ℝ => y+1
  let v := fun y : ℝ => (n : ℝ)-y
  let f := fun y => (u y+v y+1)*factor (u y) (v y) *
    (∫ x in q..1, x^(u y) * (1-x)^(v y)) +
    (q-v y/(u y+v y))*atom (u y) (v y) q
  have pos (y : ℝ) : 0 < u y+v y := by unfold u v; linarith
  suffices ContinuousOn f (Icc (-1 : ℝ) n) by
    refine this.congr fun y hy => ?_
    have a : 0 ≤ u y := by unfold u; linarith [hy.1]
    have b := sub_nonneg.mpr hy.2
    exact (tail_regular a b (pos y) hq).trans (by rw [tail_shifted a b hq])
  intro y hy
  have a : 0 < u y+1 := by unfold u; linarith [hy.1]
  have b : 0 < v y+1 := by unfold v; linarith [hy.2]
  have c : 0 < u y+v y+1 := by linarith [pos y]
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have gc (w : ℝ → ℝ) (cw : Continuous w) (h : 0 < w y) :
      ContinuousAt (fun z => Gamma (w z)) y :=
    (hasDerivAt_Gamma_of_pos h).continuousAt.comp (x := y) cw.continuousAt
  have cf : ContinuousAt (fun z => factor (u z) (v z)) y :=
    (gc (fun z => u z + v z + 1) (by fun_prop) c).div
      ((gc (fun z => u z + 1) (by fun_prop) a).mul (gc (fun z => v z + 1) (by fun_prop) b))
      (mul_ne_zero (Gamma_pos_of_pos a).ne' (Gamma_pos_of_pos b).ne')
  have cq := hq.1
  have cp := sub_pos.mpr hq.2
  have py := pos y
  unfold f atom
  apply ContinuousWithinAt.add
  · exact ((((cu.add cv).add continuous_const).continuousAt.mul cf).continuousWithinAt).mul
      (shape_integral_cont n hq y hy)
  · apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.sub (cv.continuousAt.div (cu.add cv).continuousAt py.ne')).mul
      ((cf.mul (by fun_prop (disch := positivity))).mul (by fun_prop (disch := positivity)))

variable {n : ℕ} {q x : ℝ}

theorem F_mem (hq : q ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) n) :
    F n q x ∈ Icc (0 : ℝ) 1 := by
  have m := (F_strict n hq).monotoneOn
  have e : (-1 : ℝ) ≤ n := by linarith
  constructor
  · simpa using m (left_mem_Icc.mpr e) hx hx.1
  · simpa using m hx (right_mem_Icc.mpr e) hx.2

theorem rank_spec (n : ℕ) (hq : q ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    rank n q x ∈ Icc (-1 : ℝ) n ∧ F n q (rank n q x) = x := by
  obtain ⟨y,hy,rfl⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ n by linarith)
    (F_continuous n hq) (show x ∈ Icc (F n q (-1)) (F n q n) by simpa)
  rw [rank_F hq hy]
  exact ⟨hy,rfl⟩

theorem rank_strict (n : ℕ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (rank n q) (Icc (0 : ℝ) 1) := by
  intro x hx y hy h
  obtain ⟨a,b⟩ := rank_spec n hq hx
  obtain ⟨c,d⟩ := rank_spec n hq hy
  exact ((F_strict n hq).lt_iff_lt a c).mp (by rwa [b,d])

theorem rank_continuous (n : ℕ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (rank n q) (Icc (0 : ℝ) 1) := by
  let e : Icc (-1 : ℝ) n ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun y => ⟨F n q y, F_mem hq y.property⟩
      invFun := fun z => ⟨rank n q z, (rank_spec n hq z.property).1⟩
      left_inv := fun y => Subtype.ext (rank_F hq y.property)
      right_inv := fun z => Subtype.ext (rank_spec n hq z.property).2 }
  have ce : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp (F_continuous n hq)).subtype_mk _
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (ce.continuous_symm_of_equiv_compact_to_t2))

end Critical
