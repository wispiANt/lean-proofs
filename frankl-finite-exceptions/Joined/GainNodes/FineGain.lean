module

public import Joined.WindowPair.TrialGain

@[expose] public section

/-! The gain of two conditionally independent trials as a function of the external time: with
`p_z = P(z ≤ S | u)`, the mean of `p_z(1-p_z)`. Its integral over the window is `trialGain`. -/

open MeasureTheory ProbabilityTheory Set Filter WindowPair
open scoped Topology

namespace GainNodes
noncomputable section

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]

/-- `1{z ≤ s}`. -/
def step (z s : ℝ) : ℝ := (Ici z).indicator (fun _ => (1:ℝ)) s

theorem step_of {z s : ℝ} (h : z ≤ s) : step z s = 1 := indicator_of_mem (mem_Ici.mpr h) _
theorem step_not {z s : ℝ} (h : ¬z ≤ s) : step z s = 0 := indicator_of_notMem (by simpa using h) _

theorem step_range (z s : ℝ) : 0 ≤ step z s ∧ step z s ≤ 1 := by
  by_cases h : z ≤ s
  · rw [step_of h]; norm_num
  · rw [step_not h]; norm_num

theorem step_measurable : Measurable fun y : ℝ × ℝ => step y.1 y.2 := by
  have : (fun y : ℝ × ℝ => step y.1 y.2) = {y | y.1 ≤ y.2}.indicator fun _ => 1 := by
    funext y
    by_cases h : y.1 ≤ y.2
    · rw [step_of h,indicator_of_mem (by exact h)]
    · rw [step_not h,indicator_of_notMem (by exact h)]
  rw [this]
  exact measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)

theorem step_integral (ν : Measure ℝ) (z : ℝ) : ∫ s, step z s ∂ν = ν.real (Ici z) :=
  integral_indicator_one measurableSet_Ici

theorem bounded_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- `|s-t|` as an integral over the window. -/
theorem abs_step {B s t : ℝ} (hs : s ∈ Icc (-B) B) (ht : t ∈ Icc (-B) B) :
    ∫ z in Icc (-B) B, (step z s+step z t-2*(step z s*step z t)) = |s-t| := by
  have one {w : ℝ} (hw : w ∈ Icc (-B) B) : ∫ z in Icc (-B) B, step z w = w+B := by
    have : (fun z => step z w) = (Iic w).indicator fun _ => (1:ℝ) := by
      funext z
      by_cases h : z ≤ w
      · rw [step_of h,indicator_of_mem (by exact h)]
      · rw [step_not h,indicator_of_notMem (by exact h)]
    rw [this,setIntegral_indicator measurableSet_Iic,show Icc (-B) B ∩ Iic w = Icc (-B) w by
      ext z; simp only [mem_inter_iff,mem_Icc,mem_Iic]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hw.2⟩,h.2⟩⟩]
    simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
    rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [hw.1])]; ring
  have hm (w : ℝ) : Measurable fun z => step z w :=
    step_measurable.comp (measurable_id.prodMk measurable_const)
  have hi (w : ℝ) : Integrable (fun z => step z w) (volume.restrict (Icc (-B) B)) :=
    bounded_int (hm w) (C := 1) fun z => abs_le.mpr ⟨by linarith [(step_range z w).1],
      (step_range z w).2⟩
  have mul (z : ℝ) : step z s*step z t = step z (min s t) := by
    by_cases h : z ≤ s <;> by_cases h' : z ≤ t
    · rw [step_of h,step_of h',step_of (le_min h h')]; norm_num
    · rw [step_not h',step_not fun k => h' (k.trans (min_le_right _ _))]; norm_num
    · rw [step_not h,step_not fun k => h (k.trans (min_le_left _ _))]; norm_num
    · rw [step_not h,step_not fun k => h (k.trans (min_le_left _ _))]; norm_num
  have hmin : min s t ∈ Icc (-B) B := ⟨le_min hs.1 ht.1,(min_le_left _ _).trans hs.2⟩
  simp only [mul]
  rw [integral_sub (f := fun z => step z s+step z t) ((hi s).add (hi t)) ((hi _).const_mul 2),
    integral_add (hi s) (hi t),integral_const_mul,one hs,one ht,one hmin]
  rcases le_total s t with h | h
  · rw [min_eq_left h,abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h,abs_of_nonneg (by linarith)]; ring

/-- The mean difference of two copies, from the tail. -/
theorem copies_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] {B : ℝ}
    (hB : ∀ᵐ s ∂ν, |s| ≤ B) : ∫ s, ∫ t, |s-t| ∂ν ∂ν =
      2*∫ z in Icc (-B) B, ν.real (Ici z)*(1-ν.real (Ici z)) := by
  have hr (z s : ℝ) := step_range z s
  let F (y : ℝ × ℝ) (z : ℝ) := step z y.1+step z y.2-2*(step z y.1*step z y.2)
  have hF : Measurable (Function.uncurry F) := by
    have m₁ : Measurable fun w : (ℝ × ℝ) × ℝ => step w.2 w.1.1 :=
      step_measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have m₂ : Measurable fun w : (ℝ × ℝ) × ℝ => step w.2 w.1.2 :=
      step_measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (m₁.add m₂).sub ((m₁.mul m₂).const_mul 2)
  have hFb (y z) : |F y z| ≤ 2 := by
    have h₁ := hr z y.1
    have h₂ := hr z y.2
    have h₃ := mul_le_one₀ h₁.2 h₂.1 h₂.2
    have h₄ := mul_nonneg h₁.1 h₂.1
    exact abs_le.mpr ⟨by simp only [F]; linarith,by simp only [F]; linarith⟩
  have m (z : ℝ) : Measurable (step z) := step_measurable.comp (measurable_const.prodMk measurable_id)
  have i (z : ℝ) : Integrable (step z) ν := bounded_int (m z) (C := 1) fun s =>
    abs_le.mpr ⟨by linarith [(hr z s).1],(hr z s).2⟩
  have hin (z : ℝ) : ∫ y, F y z ∂ν.prod ν = 2*(ν.real (Ici z)*(1-ν.real (Ici z))) := by
    have i₁ : Integrable (fun y : ℝ × ℝ => step z y.1) (ν.prod ν) := (i z).comp_fst ν
    have i₂ : Integrable (fun y : ℝ × ℝ => step z y.2) (ν.prod ν) := (i z).comp_snd ν
    have i₃ : Integrable (fun y : ℝ × ℝ => step z y.1*step z y.2) (ν.prod ν) := (i z).mul_prod (i z)
    simp only [F]
    rw [integral_sub (f := fun y : ℝ × ℝ => step z y.1+step z y.2) (i₁.add i₂) (i₃.const_mul 2),
      integral_add i₁ i₂,integral_const_mul,integral_prod_mul (step z) (step z),
      integral_fun_fst (step z),integral_fun_snd (step z),step_integral]
    simp only [probReal_univ,one_smul]; ring
  have hI : Integrable (Function.uncurry F) ((ν.prod ν).prod (volume.restrict (Icc (-B) B))) :=
    bounded_int hF fun w => hFb w.1 w.2
  rw [← integral_const_mul,integral_congr_ae (ae_of_all _ fun z => (hin z).symm),
    ← integral_integral_swap hI]
  refine Eq.trans ?_ (integral_prod _ hI.integral_prod_left).symm
  refine integral_congr_ae ?_
  filter_upwards [hB] with s hs
  refine integral_congr_ae ?_
  filter_upwards [hB] with t ht
  exact (abs_step (abs_le.mp hs) (abs_le.mp ht)).symm

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {u : Ω → U}

/-- `P(z ≤ S | u = y)`. -/
def condTail (S : Ω → ℝ) (u : Ω → U) (P : Measure Ω) [IsFiniteMeasure P] (z : ℝ) (y : U) : ℝ :=
  (condDistrib S u P y).real (Ici z)

/-- The gain at `z`. -/
def fineGain (S : Ω → ℝ) (u : Ω → U) (P : Measure Ω) [IsFiniteMeasure P] (z : ℝ) : ℝ :=
  ∫ x, condTail S u P z (u x)*(1-condTail S u P z (u x)) ∂P

theorem condTail_range (z : ℝ) (y : U) : 0 ≤ condTail S u P z y ∧ condTail S u P z y ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

theorem condTail_measurable : Measurable fun w : U × ℝ => condTail S u P w.2 w.1 := by
  have h := (step_measurable.comp ((measurable_snd.comp measurable_fst).prodMk
    measurable_snd : Measurable fun w : (U × ℝ) × ℝ => (w.1.2,w.2))).stronglyMeasurable
      |>.integral_kernel_prod_right'
        (κ := (condDistrib S u P).comap (Prod.fst : U × ℝ → U) measurable_fst)
  have e : (fun w : U × ℝ => condTail S u P w.2 w.1) = fun w : U × ℝ => ∫ s, step w.2 s
      ∂condDistrib S u P w.1 := by
    funext w; rw [step_integral]; rfl
  rw [e]; exact h.measurable

theorem condTail_at (hu : Measurable u) (z : ℝ) : Measurable fun x => condTail S u P z (u x) := by
  have h : Measurable fun x => (u x,z) := hu.prodMk measurable_const
  have k := (condTail_measurable (S := S) (u := u) (P := P)).comp h
  simpa only [Function.comp_def] using k

theorem gain_term (z : ℝ) (y : U) : |condTail S u P z y*(1-condTail S u P z y)| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := condTail_range (S := S) (u := u) (P := P) z y
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem fineGain_nonneg (z : ℝ) : 0 ≤ fineGain S u P z := integral_nonneg fun x => by
  obtain ⟨h₀,h₁⟩ := condTail_range (S := S) (u := u) (P := P) z (u x)
  exact mul_nonneg h₀ (by linarith)

theorem fineGain_measurable (hu : Measurable u) : Measurable (fineGain S u P) := by
  have h : Measurable fun w : ℝ × Ω => condTail S u P w.1 (u w.2)*(1-condTail S u P w.1 (u w.2)) := by
    have := (condTail_measurable (S := S) (u := u) (P := P)).comp
      ((hu.comp measurable_snd).prodMk measurable_fst : Measurable fun w : ℝ × Ω => (u w.2,w.1))
    exact this.mul (measurable_const.sub this)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem fineGain_le_one (z : ℝ) : fineGain S u P z ≤ 1 := by
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const (1:ℝ))
    (ae_of_all _ fun x => gain_term z (u x))).trans (by simp)

/-- **The integral of the gain is `𝖦`.** -/
theorem fineGain_integral (hS : Measurable S) (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, |S x| ≤ B) : ∫ z in Icc (-B) B, fineGain S u P z = trialGain S u P := by
  have hm : Measurable (Function.uncurry fun (z : ℝ) (x : Ω) =>
      condTail S u P z (u x)*(1-condTail S u P z (u x))) := by
    have := (condTail_measurable (S := S) (u := u) (P := P)).comp
      ((hu.comp measurable_snd).prodMk measurable_fst : Measurable fun w : ℝ × Ω => (u w.2,w.1))
    exact this.mul (measurable_const.sub this)
  unfold fineGain trialGain
  rw [integral_integral_swap (bounded_int hm (C := 1) fun w => gain_term _ _),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [condDistrib_bound (P := P) hS hu hB] with x hx
  change _ = 1/2*_
  rw [copies_tail _ hx]
  change _ = 1/2*(2*∫ z in Icc (-B) B, condTail S u P z (u x)*(1-condTail S u P z (u x)))
  ring

theorem guess_bound {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) : |c^2+(1-2*c)*t| ≤ 4 := by
  obtain ⟨k₁,k₂⟩ := abs_le.mp hc
  obtain ⟨k₃,k₄⟩ := ht
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem guess_kernel (hS : Measurable S) (hu : Measurable u) (z : ℝ) {c : U → ℝ}
    (hc : Measurable c) (hb : ∀ y, |c y| ≤ 1) :
    ∫ x, (c (u x)^2+(1-2*c (u x))*step z (S x)) ∂P =
      ∫ x, (c (u x)^2+(1-2*c (u x))*condTail S u P z (u x)) ∂P := by
  have ms : Measurable (step z) :=
    step_measurable.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable fun w : U × ℝ => c w.1^2+(1-2*c w.1)*step z w.2 :=
    ((hc.comp measurable_fst).pow_const 2).add ((measurable_const.sub
      ((hc.comp measurable_fst).const_mul 2)).mul (ms.comp measurable_snd))
  refine (integral_condDistrib_pair (P := P) (S := S) (u := u) hS hu hF (C := 4)
    fun w => guess_bound (hb w.1) (step_range z w.2)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have i : Integrable (step z) (condDistrib S u P (u x)) := bounded_int ms (C := 1) fun s =>
    abs_le.mpr ⟨by linarith [(step_range z s).1],(step_range z s).2⟩
  change ∫ s, (c (u x)^2+(1-2*c (u x))*step z s) ∂condDistrib S u P (u x) = _
  rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul,step_integral]
  simp only [integral_const,probReal_univ,one_smul]; rfl

/-- `E p_z(1-p_z)` is at most the mean square error of every guess `c(u)` of `1{z ≤ S}`. -/
theorem fineGain_guess (hS : Measurable S) (hu : Measurable u) (z : ℝ) {c : U → ℝ}
    (hc : Measurable c) (hb : ∀ y, |c y| ≤ 1) :
    fineGain S u P z ≤ ∫ x, (c (u x)^2+(1-2*c (u x))*step z (S x)) ∂P := by
  rw [guess_kernel hS hu z hc hb]
  have mt := condTail_at (S := S) (P := P) hu z
  have mc : Measurable fun x => c (u x) := hc.comp hu
  have i₁ : Integrable (fun x => condTail S u P z (u x)*(1-condTail S u P z (u x))) P :=
    bounded_int (mt.mul (measurable_const.sub mt)) (C := 1) fun x => gain_term z (u x)
  have i₂ : Integrable (fun x => c (u x)^2+(1-2*c (u x))*condTail S u P z (u x)) P :=
    bounded_int ((mc.pow_const 2).add ((measurable_const.sub (mc.const_mul 2)).mul mt)) (C := 4)
      fun x => guess_bound (hb _) (condTail_range z _)
  refine integral_mono i₁ i₂ fun x => ?_
  change condTail S u P z (u x)*(1-condTail S u P z (u x)) ≤
    c (u x)^2+(1-2*c (u x))*condTail S u P z (u x)
  linarith [sq_nonneg (c (u x)-condTail S u P z (u x)),
    (by ring : (c (u x)-condTail S u P z (u x))^2 =
      c (u x)^2-2*c (u x)*condTail S u P z (u x)+condTail S u P z (u x)^2),
    (by ring : condTail S u P z (u x)*(1-condTail S u P z (u x)) =
      condTail S u P z (u x)-condTail S u P z (u x)^2),
    (by ring : (1-2*c (u x))*condTail S u P z (u x) =
      condTail S u P z (u x)-2*c (u x)*condTail S u P z (u x))]

end
end GainNodes
