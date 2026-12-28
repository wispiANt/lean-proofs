module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Joined.GainNodes.FineGain

@[expose] public section

/-! The weighted integral of the gain: small with `𝖦` when the split sum has a bounded fourth
moment, and `𝖦` is small when the split sum is near a function of the data. -/

open MeasureTheory ProbabilityTheory Set Filter WindowPair
open scoped Topology

namespace GainNodes
noncomputable section

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {u : Ω → U}

theorem step_int (hS : Measurable S) (z : ℝ) : Integrable (fun x => step z (S x)) P :=
  bounded_int (step_measurable.comp (measurable_const.prodMk hS)) (C := 1) fun x =>
    abs_le.mpr ⟨by linarith [(step_range z (S x)).1],(step_range z (S x)).2⟩

/-- The gain at `z` is at most `E S⁴/z⁴`. -/
theorem fineGain_tail (hS : Measurable S) (hu : Measurable u) {B M : ℝ} (hB : ∀ x, |S x| ≤ B)
    (hM : ∫ x, S x^4 ∂P ≤ M) {z : ℝ} (hz : z ≠ 0) : fineGain S u P z ≤ M/z^4 := by
  have hz₄ : 0 < z^4 := by positivity
  have i₄ : Integrable (fun x => S x^4) P := bounded_int (hS.pow_const 4) (C := B^4) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 4
  have fin {f : Ω → ℝ} (hf : Integrable f P) (h : ∀ x, f x ≤ S x^4/z^4) :
      ∫ x, f x ∂P ≤ M/z^4 := by
    refine (integral_mono hf (i₄.div_const _) h).trans ?_
    rw [integral_div]; gcongr
  have far {y : ℝ} (h : |z| ≤ |y|) : 1 ≤ y^4/z^4 := by
    rw [le_div_iff₀ hz₄,one_mul,← Even.pow_abs (by decide : Even 4) y,
      ← Even.pow_abs (by decide : Even 4) z]
    exact pow_le_pow_left₀ (abs_nonneg _) h 4
  have pos (y : ℝ) : 0 ≤ y^4/z^4 := by positivity
  rcases lt_or_gt_of_ne hz with h | h
  · have k := fineGain_guess (P := P) hS hu z (c := fun _ => 1) measurable_const (by simp)
    refine k.trans (fin ((integrable_const _).add ((step_int hS z).const_mul _)) fun x => ?_)
    by_cases hx : z ≤ S x
    · rw [step_of hx]; linarith [pos (S x)]
    · rw [step_not hx]
      have := far (y := S x) (by
        rw [abs_of_neg h,abs_of_neg ((not_le.mp hx).trans h)]; linarith [not_le.mp hx])
      linarith
  · have k := fineGain_guess (P := P) hS hu z (c := fun _ => 0) measurable_const (by simp)
    refine k.trans (fin ((integrable_const _).add ((step_int hS z).const_mul _)) fun x => ?_)
    by_cases hx : z ≤ S x
    · rw [step_of hx]
      have := far (y := S x) (by rw [abs_of_pos h,abs_of_pos (h.trans_le hx)]; exact hx)
      linarith
    · rw [step_not hx]; linarith [pos (S x)]

/-- `𝖦 ≤ E|S-g(u)|`. -/
theorem trialGain_le (hS : Measurable S) (hu : Measurable u) {g : U → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |S x| ≤ B) (hgB : ∀ y, |g y| ≤ B) :
    trialGain S u P ≤ ∫ x, |S x-g (u x)| ∂P := by
  rw [← fineGain_integral hS hu hB]
  let F (z : ℝ) (x : Ω) := step z (S x)+step z (g (u x))-2*(step z (S x)*step z (g (u x)))
  have m₁ : Measurable fun w : ℝ × Ω => step w.1 (S w.2) :=
    step_measurable.comp (measurable_fst.prodMk (hS.comp measurable_snd))
  have m₂ : Measurable fun w : ℝ × Ω => step w.1 (g (u w.2)) :=
    step_measurable.comp (measurable_fst.prodMk ((hg.comp hu).comp measurable_snd))
  have hF : Measurable (Function.uncurry F) := (m₁.add m₂).sub ((m₁.mul m₂).const_mul 2)
  have hFb (z x) : |F z x| ≤ 2 := by
    have h₁ := step_range z (S x)
    have h₂ := step_range z (g (u x))
    have h₃ := mul_le_one₀ h₁.2 h₂.1 h₂.2
    have h₄ := mul_nonneg h₁.1 h₂.1
    exact abs_le.mpr ⟨by simp only [F]; linarith,by simp only [F]; linarith⟩
  have hI : Integrable (Function.uncurry F) ((volume.restrict (Icc (-B) B)).prod P) :=
    bounded_int hF fun w => hFb w.1 w.2
  have e : ∫ z in Icc (-B) B, ∫ x, F z x ∂P = ∫ x, |S x-g (u x)| ∂P := by
    rw [integral_integral_swap hI]
    exact integral_congr_ae (ae_of_all _ fun x => abs_step (abs_le.mp (hB x)) (abs_le.mp (hgB _)))
  rw [← e]
  refine integral_mono (bounded_int (fineGain_measurable hu) (C := 1) fun z =>
    abs_le.mpr ⟨by linarith [fineGain_nonneg (S := S) (u := u) (P := P) z],fineGain_le_one z⟩)
    hI.integral_prod_left fun z => ?_
  refine (fineGain_guess (P := P) hS hu z (c := fun y => step z (g y))
    ((step_measurable.comp (measurable_const.prodMk measurable_id)).comp hg) fun y =>
      abs_le.mpr ⟨by linarith [(step_range z (g y)).1],(step_range z (g y)).2⟩).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change step z (g (u x))^2+(1-2*step z (g (u x)))*step z (S x) = F z x
  simp only [F]
  by_cases h : z ≤ g (u x)
  · rw [step_of h]; ring
  · rw [step_not h]; ring

/-- `∫_{|z|>D}|z|^{p-4}`. -/
theorem far_power {p D : ℝ} (hp : p < 3) (hD : 0 < D) :
    Integrable (fun z : ℝ => (Ioi D).indicator (fun y => y^(p-4)) |z|) ∧
      ∫ z : ℝ, (Ioi D).indicator (fun y => y^(p-4)) |z| = 2*(D^(p-3)/(3-p)) := by
  have e : ∫ z : ℝ, (Ioi D).indicator (fun y => y^(p-4)) |z| = 2*(D^(p-3)/(3-p)) := by
    rw [integral_comp_abs (f := (Ioi D).indicator fun y : ℝ => y^(p-4)),
      setIntegral_indicator measurableSet_Ioi,show Ioi (0:ℝ) ∩ Ioi D = Ioi D by
        rw [Ioi_inter_Ioi,sup_eq_right.mpr hD.le],integral_Ioi_rpow_of_lt (by linarith) hD,
      show p-4+1 = p-3 by ring]
    rw [show (3-p) = -(p-3) by ring,div_neg,neg_div]
  refine ⟨Integrable.of_integral_ne_zero ?_,e⟩
  rw [e]
  have h₁ := Real.rpow_pos_of_pos hD (p-3)
  have h₂ : 0 < 3-p := by linarith
  positivity

/-- **The cost of the gain.** -/
theorem gain_cost (hS : Measurable S) (hu : Measurable u) {B M p D : ℝ}
    (hB : ∀ x, |S x| ≤ B) (hM₀ : 0 ≤ M) (hM : ∫ x, S x^4 ∂P ≤ M) (hp : 0 ≤ p) (hp' : p < 3)
    (hD : 1 ≤ D) : ∫ z in Icc (-B) B, (1+|z|^p)*fineGain S u P z ≤
      (1+D^p)*trialGain S u P+4*M*(D^(p-3)/(3-p)) := by
  have hD₀ : 0 < D := by linarith
  obtain ⟨i₁,e₁⟩ := far_power hp' hD₀
  have i₂ : Integrable (fineGain S u P) (volume.restrict (Icc (-B) B)) :=
    bounded_int (fineGain_measurable hu) (C := 1) fun z =>
      abs_le.mpr ⟨by linarith [fineGain_nonneg (S := S) (u := u) (P := P) z],fineGain_le_one z⟩
  have hpos (z : ℝ) : 0 ≤ (Ioi D).indicator (fun y : ℝ => y^(p-4)) |z| :=
    indicator_nonneg (fun y hy => Real.rpow_nonneg (hD₀.le.trans (le_of_lt hy)) _) _
  have hw (z : ℝ) : (1+|z|^p)*fineGain S u P z ≤
      (1+D^p)*fineGain S u P z+2*M*(Ioi D).indicator (fun y : ℝ => y^(p-4)) |z| := by
    have h₀ := fineGain_nonneg (S := S) (u := u) (P := P) z
    have hDp : 0 ≤ D^p := Real.rpow_nonneg hD₀.le _
    by_cases h : D < |z|
    · have hz : z ≠ 0 := abs_pos.mp (hD₀.trans h)
      have hz₁ : 1 ≤ |z| := hD.trans h.le
      have k := fineGain_tail (P := P) hS hu hB hM hz
      rw [indicator_of_mem (mem_Ioi.mpr h)]
      have h₁ : 1 ≤ |z|^p := Real.one_le_rpow hz₁ hp
      have h₂ : |z|^p*(1/z^4) = |z|^(p-4) := by
        rw [Real.rpow_sub (by linarith),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
          Even.pow_abs (by decide)]; ring
      calc _ ≤ (2*|z|^p)*(M/z^4) := mul_le_mul (by linarith) k h₀ (by linarith)
        _ = 2*M*(|z|^p*(1/z^4)) := by ring
        _ = 2*M*|z|^(p-4) := by rw [h₂]
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) h₀)
    · have h₁ : |z|^p ≤ D^p := Real.rpow_le_rpow (abs_nonneg _) (not_lt.mp h) hp
      have h₂ := mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) hM₀) (hpos z)
      have h₃ := mul_le_mul_of_nonneg_right (add_le_add_right h₁ 1) h₀
      linarith
  have i₃ := (i₂.const_mul (1+D^p)).add ((i₁.const_mul (2*M)).restrict (s := Icc (-B) B))
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (by
    have := Real.rpow_nonneg (abs_nonneg z) p
    change 0 ≤ 1+|z|^p; linarith) (fineGain_nonneg z)) i₃ (ae_of_all _ hw)).trans ?_
  rw [integral_add' (i₂.const_mul _) (i₁.const_mul (2*M)).restrict,integral_const_mul,
    fineGain_integral hS hu hB]
  refine add_le_add le_rfl ?_
  refine (setIntegral_le_integral (i₁.const_mul (2*M)) (ae_of_all _ fun z =>
    mul_nonneg (mul_nonneg zero_le_two hM₀) (hpos z))).trans (le_of_eq ?_)
  rw [integral_const_mul,e₁]; ring

end
end GainNodes
