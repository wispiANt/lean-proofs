module
public import FirstFailure.Branch
public import FirstFailure.Tail

@[expose] public section

/-! Change variables separately on the two open gamma intervals. -/
open Real MeasureTheory Set
noncomputable section
namespace FirstFailure

def weight (s : ℕ) (w : ℝ) := exp (-(s : ℝ)*u w)
def upper (a w : ℝ) := K w * exp (-a*hi w)
def lower (a w : ℝ) := J w * exp (-a*lo w)
def scale (s : ℕ) (a : ℝ) := (s+a)^(s+1)*exp (-(s : ℝ))
def F (s : ℕ) (a : ℝ) := mass s (s+a)

lemma rescale (s : ℕ) (a y d w : ℝ) (hy : 0 < y) (he : H y = u w) :
    ((s : ℝ)+a)*d * (((s+a)*y)^s * exp (-((s+a)*y))) =
    scale s a * (weight s w * (d * exp (-a*y))) := by
  unfold scale weight
  rw [← he, H, mul_pow, pow_succ, show y^s = exp (s*log y) by rw [exp_nat_mul, exp_log hy]]
  rw [show -((s+a)*y) = -((s : ℝ)*y) + -a*y by ring, exp_add,
    show -(s : ℝ)*(y-1-log y) = (s*log y + -(s*y)) + s by ring,
    exp_add (s*log y + -(s*y)), exp_add (s*log y), exp_neg (s : ℝ)]
  have := exp_pos s
  field_simp

lemma changeBranch (s : ℕ) {a : ℝ} (ha : 0 < a)
    (y d j : ℝ → ℝ) (hd : ∀ w > 0, HasDerivAt y (d w) w)
    (hj : ∀ w > 0, |d w| = j w) (hy : ∀ w > 0, 0 < y w)
    (he : ∀ w > 0, H (y w) = u w) (hi' : InjOn y (Ioi 0)) :
    let U := (fun w => (s+a)*y w) '' Ioi 0
    let b := fun w => weight s w * (j w * exp (-a*y w))
    IntegrableOn b (Ioi 0) ∧
      scale s a * (∫ w in Ioi 0, b w) = ∫ x in U, x^s * exp (-x) := by
  intro U b
  have hc : 0 < (s : ℝ)+a := by positivity
  have hp : 0 < scale s a := by unfold scale; positivity
  let g := fun x : ℝ => x^s * exp (-x)
  let v := fun w => (s+a)*y w
  let v' := fun w => (s+a)*d w
  have dv : ∀ w ∈ Ioi 0, HasDerivWithinAt v (v' w) (Ioi 0) w :=
    fun w hw => ((hd w hw).const_mul _).hasDerivWithinAt
  have iv : InjOn v (Ioi 0) := fun _ hx _ hz h => hi' hx hz (mul_left_cancel₀ hc.ne' h)
  have ig : IntegrableOn g U := (gammaInt s le_rfl).mono_set (by
    rintro _ ⟨w,hw,rfl⟩
    exact mul_pos hc (hy w hw))
  have e : EqOn (fun w => |v' w| • g (v w)) (fun w => scale s a * b w) (Ioi 0) := by
    intro w hw
    simp only [v', abs_mul, abs_of_pos hc, hj w hw, smul_eq_mul]
    exact rescale s a _ _ _ (hy w hw) (he w hw)
  have ib := ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi dv iv g).mp
    ig).congr_fun e measurableSet_Ioi
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, IntegrableOn] using
      ib.const_mul (scale s a)⁻¹
  · exact (integral_const_mul _ _).symm.trans ((setIntegral_congr_fun measurableSet_Ioi e).symm.trans
      (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dv iv g).symm)

lemma upperMass (s : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (weight s * upper a) (Ioi 0) ∧
    scale s a * (∫ w in Ioi 0, (weight s * upper a) w) = s.factorial * F s a := by
  have h := changeBranch s ha hi K K (fun _ => hiDeriv) (fun _ hw => abs_of_pos (Kpos hw))
    (fun _ hw => zero_lt_one.trans (hiGt hw)) (fun _ => shared) hiMono.injOn
  have hc : 0 < (s : ℝ)+a := by positivity
  rw [hiImage hc] at h
  exact ⟨h.1,h.2.trans (tail_mass s hc.le)⟩

lemma lowerMass (s : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (weight s * lower a) (Ioi 0) ∧
    scale s a * (∫ w in Ioi 0, (weight s * lower a) w) = s.factorial * (1-F s a) := by
  have h := changeBranch s ha lo (fun w => -J w) J (fun _ => loDeriv)
    (fun _ hw => by rw [abs_neg, abs_of_pos (Jpos hw)]) (fun _ => loPos) (fun _ _ => rfl) loAnti.injOn
  have hc : 0 < (s : ℝ)+a := by positivity
  rw [loImage hc] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have i := gammaInt s (le_refl 0)
  have e := setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := (s : ℝ)+a))
    measurableSet_Ioi (i.mono_set Ioc_subset_Ioi_self) (gammaInt s hc.le)
  rw [Ioc_union_Ioi_eq_Ioi hc.le, integral_Ioc_eq_integral_Ioo] at e
  have m : mass s 0 = 1 := by
    simp [mass, zero_pow_eq, ite_div]
  unfold F
  have t := tail_mass s hc.le
  have b := tail_mass s (le_refl 0)
  rw [m] at b
  unfold tail at t b
  linarith

end FirstFailure
