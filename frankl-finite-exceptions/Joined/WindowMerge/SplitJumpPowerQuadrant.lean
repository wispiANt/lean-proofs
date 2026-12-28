module

public import Mathlib.Analysis.MeanInequalities
public import Joined.WindowMerge.SplitMixedKernel

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

/-- The mixed-jump contribution of one centered quadrant, with the same
coefficient for either sign of each centered coordinate. -/
theorem split_jump_power_quadrant (A B : ℝ → ℝ) (D : ℝ × ℝ → ℝ)
    (R h p k : ℝ) (hR : 0 < R) (hh : 2 ≤ h) (hh₃ : h ≤ 3)
    (hp : h < p) (hk : 0 ≤ k)
    (hA : Measurable A) (hB : Measurable B) (hD : Measurable D)
    (hA' : ∀ x, A x ∈ Icc (0:ℝ) 1) (hB' : ∀ x, B x ∈ Icc (0:ℝ) 1)
    (hD₁ : ∀ z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R,
      |D z| ≤ k*(A z.1)^(1-1/p)*(B z.2)^(1/p))
    (hD₂ : ∀ z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R,
      |D z| ≤ k*(A z.1)^(1/p)*(B z.2)^(1-1/p)) :
    let m := volume.restrict (Ioc (0:ℝ) R)
    let a := ∫ x, x^(h-1)*A x ∂m
    let b := ∫ y, y^(h-1)*B y ∂m
    let C := R/(h^(1/p)*(1-(h-1)/(p-1))^(1-1/p))
    (∫ z : ℝ × ℝ, (z.1+z.2)^(h-1)*|D z| ∂m.prod m) ≤ 4*k*C*(a+b) := by
  intro m a b C
  let q := 1/p
  let r := 1-1/p
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 < p := by linarith
  have hq : 0 < q := div_pos zero_lt_one hp₀
  have hr : 0 < r := by dsimp [r]; rw [sub_pos, div_lt_one hp₀]; exact hp₁
  have hq₁ : q ≤ 1 := (div_le_one hp₀).2 hp₁.le
  have hr₁ : r ≤ 1 := by dsimp only [r]; linarith only [hq]
  have hqr : r+q=1 := by dsimp only [r,q]; ring
  have hh₀ : 0 ≤ h-1 := by linarith
  have hh₂ : h-1 ≤ 2 := by linarith
  let I := Ioc (0:ℝ) R
  have ha : ∀ᵐ x ∂m, x ∈ I := ae_restrict_mem measurableSet_Ioc
  have hpairs : ∀ᵐ z ∂m.prod m, z ∈ I ×ˢ I := by
    exact ((Measure.quasiMeasurePreserving_fst (μ := m) (ν := m)).ae ha).and
      ((Measure.quasiMeasurePreserving_snd (μ := m) (ν := m)).ae ha)
  have hpow₁ (x e : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) : x^e ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 he
  have hbounded (G : ℝ → ℝ) (hG : Measurable G) (hG' : ∀ x, G x ∈ Icc (0:ℝ) 1) :
      ∀ e : ℝ, 0 ≤ e →
        Integrable (fun x => x^(h-1)*(G x)^e) m ∧ Integrable (fun x => (G x)^e) m := by
    intro e he
    have hmG := ((Real.continuous_rpow_const he).measurable.comp hG)
    have hmx := (Real.continuous_rpow_const hh₀).measurable
    constructor
    · refine (integrable_const (R^(h-1) : ℝ)).mono' (hmx.mul hmG).aestronglyMeasurable ?_
      filter_upwards [ha] with x hx
      change ‖x^(h-1)*(G x)^e‖ ≤ R^(h-1)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (hG' x).1 _))]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (hpow₁ _ _ (hG' x) he)).trans
        (Real.rpow_le_rpow hx.1.le hx.2 hh₀)
    · refine (integrable_const (1:ℝ)).mono' hmG.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hG' x).1 _)]
        exact hpow₁ _ _ (hG' x) he
  have hI_A : Integrable (fun x => x^(h-1)*A x) m := by
    simpa only [Real.rpow_one] using (hbounded A hA hA' 1 zero_le_one).1
  have hI_B : Integrable (fun x => x^(h-1)*B x) m := by
    simpa only [Real.rpow_one] using (hbounded B hB hB' 1 zero_le_one).1
  let L (x : ℝ) := x^(h-1)*(A x)^r
  let G (y : ℝ) := (B y)^q
  let H (x : ℝ) := (A x)^q
  let J (y : ℝ) := y^(h-1)*(B y)^r
  have hL := (hbounded A hA hA' r hr.le).1
  have hG := (hbounded B hB hB' q hq.le).2
  have hH := (hbounded A hA hA' q hq.le).2
  have hJ := (hbounded B hB hB' r hr.le).1
  have hxyt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (x+y)^(h-1) ≤ 4*(x^(h-1)+y^(h-1)) := by
    have hmax := Real.rpow_le_rpow (add_nonneg hx hy)
      (show x+y ≤ 2*max x y by linarith [le_max_left x y, le_max_right x y]) hh₀
    rw [Real.mul_rpow (by norm_num) (hx.trans (le_max_left _ _))] at hmax
    have ht : (2:ℝ)^(h-1) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hh₂).trans_eq (by norm_num [Real.rpow_two])
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy] at hmax
      nlinarith only [hmax, mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hy (h-1)),
        Real.rpow_nonneg hx (h-1)]
    · rw [max_eq_left hyx] at hmax
      nlinarith only [hmax, mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hx (h-1)),
        Real.rpow_nonneg hy (h-1)]
  have hpoint : ∀ᵐ z : ℝ × ℝ ∂m.prod m,
      (z.1+z.2)^(h-1)*|D z| ≤ 4*k*(L z.1*G z.2+H z.1*J z.2) := by
    filter_upwards [hpairs] with z hz
    have hx := hz.1.1.le
    have hy := hz.2.1.le
    have h1 := mul_le_mul_of_nonneg_right (hxyt z.1 z.2 hx hy) (abs_nonneg (D z))
    have h2 := mul_le_mul_of_nonneg_left (hD₁ z hz) (Real.rpow_nonneg hx (h-1))
    have h3 := mul_le_mul_of_nonneg_left (hD₂ z hz) (Real.rpow_nonneg hy (h-1))
    dsimp only [L,G,H,J]
    linarith only [h1, show 4*(z.1^(h-1)+z.2^(h-1))*|D z| =
      4*(z.1^(h-1)*|D z|+z.2^(h-1)*|D z|) by ring,
      show 4*k*(z.1^(h-1)*A z.1^r*B z.2^q+A z.1^q*(z.2^(h-1)*B z.2^r)) =
        4*(z.1^(h-1)*(k*A z.1^r*B z.2^q)+z.2^(h-1)*(k*A z.1^q*B z.2^r)) by ring,
      h2,h3]
  have hmajor : Integrable (fun z : ℝ × ℝ => (4*k)*(L z.1*G z.2+H z.1*J z.2)) (m.prod m) :=
    ((hL.mul_prod hG).add (hH.mul_prod hJ)).const_mul _
  have hminor : Integrable (fun z : ℝ × ℝ => (z.1+z.2)^(h-1)*|D z|) (m.prod m) := by
    apply hmajor.mono' (((Real.continuous_rpow_const hh₀).measurable.comp
      (measurable_fst.add measurable_snd)).mul (continuous_abs.measurable.comp hD)).aestronglyMeasurable
    filter_upwards [hpoint,hpairs] with z hbound hz
    change ‖(z.1+z.2)^(h-1)*|D z|‖ ≤ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (add_nonneg hz.1.1.le hz.2.1.le) _) (abs_nonneg (D z)))] using hbound
  refine (integral_mono_ae hminor hmajor hpoint).trans ?_
  rw [integral_const_mul]
  have hp1 : (∫ z : ℝ × ℝ, L z.1*G z.2+H z.1*J z.2 ∂m.prod m) =
      (∫ x, L x ∂m)*(∫ y, G y ∂m)+(∫ x, H x ∂m)*(∫ y, J y ∂m) := by
    have hLG : Integrable (fun z : ℝ × ℝ => L z.1*G z.2) (m.prod m) := hL.mul_prod hG
    have hHJ : Integrable (fun z : ℝ × ℝ => H z.1*J z.2) (m.prod m) := hH.mul_prod hJ
    rw [integral_add hLG hHJ, integral_prod_mul L G, integral_prod_mul H J]
  rw [hp1, mul_assoc (4*k) C]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hk)
  have ht₁ := split_mixed_kernel_power A B R h p hR (by linarith) hp
    (fun x => (hA' x).1) (fun x => (hB' x).1) hI_A hI_B
  have ht₂ := split_mixed_kernel_power B A R h p hR (by linarith) hp
    (fun x => (hB' x).1) (fun x => (hA' x).1) hI_B hI_A
  have ha₀ : 0 ≤ a := integral_nonneg_of_ae (ha.mono fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (hA' x).1)
  have hb₀ : 0 ≤ b := integral_nonneg_of_ae (ha.mono fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (hB' x).1)
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hpos : 0 ≤ 1-(h-1)/(p-1) := by
      rw [sub_nonneg, div_le_one (by linarith : 0 < p-1)]; linarith
    positivity
  have hya := Real.geom_mean_le_arith_mean2_weighted hr.le hq.le ha₀ hb₀ hqr
  have hyb := Real.geom_mean_le_arith_mean2_weighted hr.le hq.le hb₀ ha₀ hqr
  dsimp only at ht₁ ht₂
  rw [mul_assoc] at ht₁ ht₂
  have ht₁' : (∫ x, L x ∂m)*(∫ y, G y ∂m) ≤ C*(r*a+q*b) :=
    ht₁.trans (mul_le_mul_of_nonneg_left hya hC)
  have ht₂' : (∫ y, J y ∂m)*(∫ x, H x ∂m) ≤ C*(r*b+q*a) :=
    ht₂.trans (mul_le_mul_of_nonneg_left hyb hC)
  rw [mul_comm (∫ x, H x ∂m)]
  exact (add_le_add ht₁' ht₂').trans_eq (by linear_combination (C*(a+b))*hqr)

end
end WindowMerge
