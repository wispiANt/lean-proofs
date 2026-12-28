module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

/-! Two conditionally independent trials. `trialGain S u P` is `½E|S-S'|`, where `S'` is a
copy of `S`, conditionally independent of `S` given `u`. -/

namespace WindowPair

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]

/-- `𝖦 = ½E|S-S'|`, §17. -/
noncomputable def trialGain (S : Ω → ℝ) (u : Ω → U) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (1/2)*∫ x, ∫ s, ∫ t, |s-t| ∂condDistrib S u P (u x) ∂condDistrib S u P (u x) ∂P

theorem trialGain_nonneg (S : Ω → ℝ) (u : Ω → U) (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ trialGain S u P := by
  unfold trialGain
  have : 0 ≤ ∫ x, ∫ s, ∫ t, |s-t| ∂condDistrib S u P (u x) ∂condDistrib S u P (u x) ∂P :=
    integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  positivity

/-- Cauchy–Schwarz for bounded measurable functions. -/
theorem abs_integral_mul_le {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ x, f x*g x ∂P| ≤ Real.sqrt (∫ x, f x^2 ∂P)*Real.sqrt (∫ x, g x^2 ∂P) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (Real.HolderConjugate.two_two)
    (f := fun x => |f x|) (g := fun x => |g x|)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hf.abs) (by rw [ENNReal.ofReal_ofNat]; exact hg.abs)
  have h₁ : |∫ x, f x*g x ∂P| ≤ ∫ x, (|f x|)*(|g x|) ∂P := by
    simpa only [abs_mul] using abs_integral_le_integral_abs (f := fun x => f x*g x) (μ := P)
  refine h₁.trans (h.trans_eq ?_)
  simp only [Real.rpow_two,sq_abs,Real.sqrt_eq_rpow]

/-- `(y-y')² ≤ 8δ|y-y'|+16(m²+m'²)`, `m = (|y|-2δ)₊`. -/
theorem sq_sub_le_excess {δ : ℝ} (hδ : 0 ≤ δ) (y z : ℝ) :
    (y-z)^2 ≤ 8*δ*|y-z|+16*((max (|y|-2*δ) 0)^2+(max (|z|-2*δ) 0)^2) := by
  have ha : 0 ≤ |y-z| := abs_nonneg _
  have ht : |y-z| ≤ |y|+|z| := abs_sub y z
  rw [← sq_abs (y-z)]
  have hy := le_max_left (|y|-2*δ) 0
  have hz := le_max_left (|z|-2*δ) 0
  have hy₀ := le_max_right (|y|-2*δ) 0
  have hz₀ := le_max_right (|z|-2*δ) 0
  set a := max (|y|-2*δ) 0
  set b := max (|z|-2*δ) 0
  set w := |y-z|
  -- `w ≤ a+b+4δ`
  have hw : w ≤ a+b+4*δ := by linarith
  by_cases h : w ≤ 8*δ
  · nlinarith [sq_nonneg a,sq_nonneg b]
  · have h₁ : w ≤ 2*(a+b) := by linarith
    have h₂ : w^2 ≤ (2*(a+b))^2 := pow_le_pow_left₀ ha h₁ 2
    nlinarith [sq_nonneg (a-b),mul_nonneg hδ ha,sq_nonneg a,sq_nonneg b]

section
variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {u : Ω → U} {g : U → ℝ} {B δ : ℝ}

/-- Expectations of functions of `(u,S)` through the conditional law. -/
theorem integral_condDistrib_pair (hS : Measurable S) (hu : Measurable u) {F : U × ℝ → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    (∫ x, F (u x,S x) ∂P) = ∫ x, ∫ s, F (u x,s) ∂condDistrib S u P (u x) ∂P := by
  have h₁ : P.map (fun x => (u x,S x)) = (P.map u) ⊗ₘ condDistrib S u P :=
    (compProd_map_condDistrib hu.aemeasurable hS.aemeasurable).symm
  have : IsFiniteMeasure (P.map u) := Measure.isFiniteMeasure_map _ _
  have hi : Integrable F ((P.map u) ⊗ₘ condDistrib S u P) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  calc
    _ = ∫ z, F z ∂P.map (fun x => (u x,S x)) :=
      (integral_map (hu.prodMk hS).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, ∫ s, F (y,s) ∂condDistrib S u P y ∂P.map u := by
      rw [h₁,Measure.integral_compProd hi]
    _ = _ := integral_map hu.aemeasurable
      hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable

/-- The conditional law of a bounded variable is bounded. -/
theorem condDistrib_bound (hS : Measurable S) (hu : Measurable u) (hB : ∀ x, |S x| ≤ B) :
    ∀ᵐ x ∂P, ∀ᵐ s ∂condDistrib S u P (u x), |s| ≤ B := by
  let E : Set ℝ := {s | |s| ≤ B}ᶜ
  have hE : MeasurableSet E := (measurableSet_le continuous_abs.measurable measurable_const).compl
  have hm : Measurable (fun z : U × ℝ => E.indicator (fun _ => (1:ℝ)) z.2) :=
    (measurable_const.indicator hE).comp measurable_snd
  have h := integral_condDistrib_pair (P := P) (C := 1) hS hu hm (fun z => by
    by_cases hz : z.2 ∈ E <;> simp [hz])
  have h₀ : (∫ x, E.indicator (fun _ => (1:ℝ)) (S x) ∂P) = 0 := by
    have : ∀ x, E.indicator (fun _ => (1:ℝ)) (S x) = 0 := fun x =>
      Set.indicator_of_notMem (by simpa [E] using hB x) _
    simp [this]
  rw [h₀] at h
  have h₁ (x : Ω) : (∫ s, E.indicator (fun _ => (1:ℝ)) s ∂condDistrib S u P (u x)) =
      (condDistrib S u P (u x)).real E := integral_indicator_one hE
  simp only [h₁] at h
  have hi : Integrable (fun x => (condDistrib S u P (u x)).real E) P :=
    integrable_toReal_condDistrib hu.aemeasurable hE
  have h₂ := (integral_eq_zero_iff_of_nonneg (fun _ => measureReal_nonneg) hi).mp h.symm
  filter_upwards [h₂] with x hx
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hx

/-- The variance as half the mean square of a difference of two copies. -/
theorem variance_two_copies (ν : Measure ℝ) [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : MemLp f 2 ν) :
    (∫ s, (f s-∫ t, f t ∂ν)^2 ∂ν) = (1/2)*∫ s, ∫ t, (f s-f t)^2 ∂ν ∂ν := by
  have h₁ : Integrable f ν := hf.integrable (by norm_num)
  have h₂ : Integrable (fun s => f s^2) ν := hf.integrable_sq
  set a := ∫ t, f t ∂ν
  have hin (s : ℝ) : (∫ t, (f s-f t)^2 ∂ν) = f s^2-2*f s*a+∫ t, f t^2 ∂ν := by
    have : (fun t => (f s-f t)^2) = fun t => (f s^2-2*f s*f t)+f t^2 := by funext t; ring
    have hi : Integrable (fun t => 2*f s*f t) ν := h₁.const_mul _
    have hj : Integrable (fun t => f s^2-2*f s*f t) ν := (integrable_const _).sub hi
    rw [this,integral_add hj h₂,integral_sub (integrable_const _) hi,integral_const_mul]
    simp [a]
  have hl : (∫ s, (f s-a)^2 ∂ν) = (∫ t, f t^2 ∂ν)-a^2 := by
    have : (fun t => (f t-a)^2) = fun t => (f t^2-(2*a)*f t)+a^2 := by funext t; ring
    have hi : Integrable (fun t => 2*a*f t) ν := h₁.const_mul _
    have hj : Integrable (fun t => f t^2-2*a*f t) ν := h₂.sub hi
    rw [this,integral_add hj (integrable_const _),integral_sub h₂ hi,integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    change _-2*a*a+_ = _
    ring
  rw [hl]
  simp only [hin]
  have h₃ : Integrable (fun s => f s^2-2*f s*a) ν :=
    h₂.sub ((h₁.const_mul 2).mul_const a)
  rw [integral_add h₃ (integrable_const _),integral_sub h₂ ((h₁.const_mul 2).mul_const a),
    integral_mul_const,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  change _ = (1/2)*(_-2*a*a+_)
  ring

/-- The conditional form of `residual_le`. -/
theorem two_copies_excess (ν : Measure ℝ) [IsProbabilityMeasure ν] {c : ℝ → ℝ}
    (hc : Measurable c) (hB : 0 ≤ B) (hcB : ∀ s, |c s| ≤ B) (a : ℝ) (ha : |a| ≤ B) (hδ : 0 ≤ δ) :
    (∫ s, (c s-∫ t, c t ∂ν)^2 ∂ν) ≤ 4*δ*(∫ s, ∫ t, |c s-c t| ∂ν ∂ν)+
      16*∫ s, (max (|c s-a|-2*δ) 0)^2 ∂ν := by
  have hbd {F : ℝ → ℝ} (hF : Measurable F) (C : ℝ) (hC : ∀ s, |F s| ≤ C) : Integrable F ν :=
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hdiff (s t) : |c s-c t| ≤ 2*B := by
    have := abs_sub (c s) (c t); have := hcB s; have := hcB t; linarith
  let m (s : ℝ) := (max (|c s-a|-2*δ) 0)^2
  have hm : Measurable m :=
    (((continuous_abs.measurable.comp (hc.sub_const a)).sub_const _).max measurable_const).pow_const 2
  have hmi : Integrable m ν := hbd hm ((2*B)^2) fun s => by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
    have := abs_sub (c s) a; have := hcB s; linarith
  let D (s : ℝ) := ∫ t, |c s-c t| ∂ν
  have hDm : Measurable D :=
    (StronglyMeasurable.integral_prod_right (f := fun s t => |c s-c t|)
      (continuous_abs.measurable.comp ((hc.comp measurable_fst).sub
        (hc.comp measurable_snd))).stronglyMeasurable).measurable
  have hDi : Integrable D ν := hbd hDm (2*B) fun s => by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (2*B)) (Filter.Eventually.of_forall fun t => ?_)).trans (by simp)
    change |(|c s-c t|)| ≤ 2*B
    rw [abs_abs]; exact hdiff s t
  set A := ∫ s, m s ∂ν with hA
  have h₂ (s : ℝ) : (∫ t, (c s-c t)^2 ∂ν) ≤ 8*δ*D s+(16*m s+16*A) := by
    have hi : Integrable (fun t => 8*δ*|c s-c t|) ν :=
      (hbd (continuous_abs.measurable.comp (measurable_const.sub hc)) (2*B) (fun t => by
        change |(|c s-c t|)| ≤ _
        rw [abs_abs]; exact hdiff s t)).const_mul _
    have hj : Integrable (fun t => 16*m t) ν := hmi.const_mul _
    have hk : Integrable (fun t => 16*m s+16*m t) ν := (integrable_const _).add hj
    calc
      _ ≤ ∫ t, (8*δ*|c s-c t|+(16*m s+16*m t)) ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => sq_nonneg _)
          (hi.add hk) (Filter.Eventually.of_forall fun t => ?_)
        have := sq_sub_le_excess hδ (c s-a) (c t-a)
        rw [sub_sub_sub_cancel_right] at this
        change (c s-c t)^2 ≤ 8*δ*|c s-c t|+(16*m s+16*m t)
        simp only [m]; linarith
      _ = _ := by
        rw [integral_add hi hk,integral_add (integrable_const _) hj,integral_const_mul,
          integral_const_mul]
        simp [hA,D,integral_const_mul]
  have h₁ := variance_two_copies ν (MemLp.of_bound hc.aestronglyMeasurable B
    (Filter.Eventually.of_forall hcB))
  have h₃ : (∫ s, ∫ t, (c s-c t)^2 ∂ν ∂ν) ≤ 8*δ*(∫ s, D s ∂ν)+(16*A+16*A) := by
    have hi : Integrable (fun s => 8*δ*D s) ν := hDi.const_mul _
    have hj : Integrable (fun s => 16*m s) ν := hmi.const_mul _
    have hk : Integrable (fun s => 16*m s+16*A) ν := hj.add (integrable_const _)
    calc
      _ ≤ ∫ s, (8*δ*D s+(16*m s+16*A)) ∂ν :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun s => integral_nonneg fun t => sq_nonneg _)
          (hi.add hk) (Filter.Eventually.of_forall h₂)
      _ = _ := by
        rw [integral_add hi hk,integral_add hj (integrable_const _),integral_const_mul,
          integral_const_mul]
        simp [hA]
  rw [h₁]
  change (1/2)*_ ≤ 4*δ*(∫ s, D s ∂ν)+16*A
  linarith

noncomputable def clamp (B s : ℝ) : ℝ := max (-B) (min s B)

theorem clamp_eq {s : ℝ} (h : |s| ≤ B) : clamp B s = s := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [clamp,min_eq_left h₂,max_eq_right h₁]

theorem clamp_abs (hB : 0 ≤ B) (s : ℝ) : |clamp B s| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clamp_measurable : Measurable (clamp B) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- The conditional mean of `S` given `u`. -/
noncomputable def condMean (S : Ω → ℝ) (u : Ω → U) (P : Measure Ω) [IsFiniteMeasure P] (B : ℝ)
    (y : U) : ℝ := ∫ s, clamp B s ∂condDistrib S u P y

theorem condMean_measurable : Measurable (condMean S u P B) :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := condDistrib S u P)
    (f := fun z : U × ℝ => clamp B z.2)
    (clamp_measurable.comp measurable_snd).stronglyMeasurable).measurable

theorem condMean_abs (hB : 0 ≤ B) (y : U) : |condMean S u P B y| ≤ B := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const B) (Filter.Eventually.of_forall fun s => clamp_abs hB s)).trans ?_
  simp

/-- `E Var(S|u) ≤ 8δ𝖦+16E(|Y|-2δ)₊²` with `Y = S-g(u)`: §17, before the display for `EYZ`. -/
theorem residual_le (hS : Measurable S) (hu : Measurable u) (hg : Measurable g)
    (hB : ∀ x, |S x| ≤ B) (hgB : ∀ y, |g y| ≤ B) (hδ : 0 ≤ δ) :
    (∫ x, (S x-condMean S u P B (u x))^2 ∂P) ≤
      8*δ*trialGain S u P+16*∫ x, (max (|S x-g (u x)|-2*δ) 0)^2 ∂P := by
  obtain ⟨x₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x₀)
  let κ := condDistrib S u P
  let c := clamp B
  have hc : Measurable c := clamp_measurable
  have hcB : ∀ s, |c s| ≤ B := clamp_abs hB₀
  let m (y : U) (s : ℝ) := (max (|c s-g y|-2*δ) 0)^2
  have hmm : Measurable (fun z : U × ℝ => m z.1 z.2) :=
    (((continuous_abs.measurable.comp ((hc.comp measurable_snd).sub
      (hg.comp measurable_fst))).sub_const _).max measurable_const).pow_const 2
  have hmB (y s) : |m y s| ≤ (2*B)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
    have := abs_sub (c s) (g y); have := hcB s; have := hgB y; linarith
  -- the left side
  have hL : (∫ x, (S x-condMean S u P B (u x))^2 ∂P) =
      ∫ x, ∫ s, (c s-condMean S u P B (u x))^2 ∂κ (u x) ∂P := by
    rw [← integral_condDistrib_pair (P := P) (C := (2*B)^2) hS hu
      (F := fun z => (c z.2-condMean S u P B z.1)^2)
      (((hc.comp measurable_snd).sub (condMean_measurable.comp measurable_fst)).pow_const 2)
      (fun z => by
        rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have := abs_sub (c z.2) (condMean S u P B z.1)
        have := hcB z.2; have := condMean_abs (S := S) (u := u) (P := P) hB₀ z.1; linarith)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change _ = (clamp B (S x)-_)^2
      rw [clamp_eq (hB x)])
  have hR : (∫ x, (max (|S x-g (u x)|-2*δ) 0)^2 ∂P) = ∫ x, ∫ s, m (u x) s ∂κ (u x) ∂P := by
    rw [← integral_condDistrib_pair (P := P) (C := (2*B)^2) hS hu hmm fun z => hmB _ _]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change _ = (max (|clamp B (S x)-_|-_) _)^2
      rw [clamp_eq (hB x)])
  let G (y : U) := ∫ s, ∫ t, |c s-c t| ∂κ y ∂κ y
  have hGin (y : U) : Measurable (fun s => ∫ t, |c s-c t| ∂κ y) :=
    (StronglyMeasurable.integral_prod_right (f := fun s t => |c s-c t|)
      (continuous_abs.measurable.comp ((hc.comp measurable_fst).sub
        (hc.comp measurable_snd))).stronglyMeasurable).measurable
  have hGb (y : U) (s : ℝ) : |∫ t, |c s-c t| ∂κ y| ≤ 2*B := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (2*B)) (Filter.Eventually.of_forall fun t => ?_)).trans (by simp)
    change |(|c s-c t|)| ≤ 2*B
    rw [abs_abs]
    have := abs_sub (c s) (c t); have := hcB s; have := hcB t; linarith
  have hpt (y : U) : (∫ s, (c s-condMean S u P B y)^2 ∂κ y) ≤
      4*δ*G y+16*∫ s, m y s ∂κ y := two_copies_excess (κ y) hc hB₀ hcB (g y) (hgB y) hδ
  -- integrate over `u`
  have hGu : Measurable G := by
    have h₁ : StronglyMeasurable (fun z : (U × ℝ) × ℝ => |c z.1.2-c z.2|) :=
      (continuous_abs.measurable.comp ((hc.comp (measurable_snd.comp measurable_fst)).sub
        (hc.comp measurable_snd))).stronglyMeasurable
    have h₂ := h₁.integral_kernel_prod_right' (κ := κ.comap (Prod.fst : U × ℝ → U) measurable_fst)
    exact (h₂.integral_kernel_prod_right' (κ := κ)).measurable
  have hGuB (y : U) : |G y| ≤ 2*B := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (2*B)) (Filter.Eventually.of_forall fun s => hGb y s)).trans (by simp)
  have hGi : Integrable (fun x => G (u x)) P :=
    Integrable.of_bound (hGu.comp hu).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => hGuB (u x))
  have hMu : Measurable (fun y => ∫ s, m y s ∂κ y) :=
    (hmm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hMi : Integrable (fun x => ∫ s, m (u x) s ∂κ (u x)) P := by
    refine Integrable.of_bound (hMu.comp hu).aestronglyMeasurable ((2*B)^2)
      (Filter.Eventually.of_forall fun x => ?_)
    refine (abs_integral_le_integral_abs).trans ?_
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall fun s => hmB (u x) s)).trans (by simp)
  have hgain : trialGain S u P = (1/2)*∫ x, G (u x) ∂P := by
    unfold trialGain
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [condDistrib_bound (P := P) hS hu hB] with x hx
    refine integral_congr_ae ?_
    filter_upwards [hx] with s hs
    refine integral_congr_ae ?_
    filter_upwards [hx] with t ht
    change _ = |clamp B s-clamp B t|
    rw [clamp_eq hs,clamp_eq ht]
  rw [hL,hR,hgain]
  calc
    _ ≤ ∫ x, (4*δ*G (u x)+16*∫ s, m (u x) s ∂κ (u x)) ∂P :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => integral_nonneg fun s => sq_nonneg _)
        ((hGi.const_mul _).add (hMi.const_mul _)) (Filter.Eventually.of_forall fun x => hpt (u x))
    _ = _ := by
      rw [integral_add (hGi.const_mul _) (hMi.const_mul _),integral_const_mul,integral_const_mul]
      ring

/-- `‖E[S|u]-g(u)‖₂ ≤ ‖S-g(u)‖₂`. -/
theorem condMean_sub_sq_le (hS : Measurable S) (hu : Measurable u) (hg : Measurable g)
    (hB : ∀ x, |S x| ≤ B) (hgB : ∀ y, |g y| ≤ B) :
    (∫ x, (condMean S u P B (u x)-g (u x))^2 ∂P) ≤ ∫ x, (S x-g (u x))^2 ∂P := by
  obtain ⟨x₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x₀)
  let κ := condDistrib S u P
  let c := clamp B
  have hc : Measurable c := clamp_measurable
  have hcB : ∀ s, |c s| ≤ B := clamp_abs hB₀
  let F (z : U × ℝ) := (c z.2-g z.1)^2
  have hF : Measurable F := ((hc.comp measurable_snd).sub (hg.comp measurable_fst)).pow_const 2
  have hFb (z) : |F z| ≤ (2*B)^2 := by
    change |(c z.2-g z.1)^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (c z.2-g z.1)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_sub (c z.2) (g z.1); have := hcB z.2; have := hgB z.1; linarith
  have hR : (∫ x, (S x-g (u x))^2 ∂P) = ∫ x, ∫ s, F (u x,s) ∂κ (u x) ∂P := by
    rw [← integral_condDistrib_pair (P := P) (C := (2*B)^2) hS hu hF hFb]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change _ = (clamp B (S x)-_)^2
      rw [clamp_eq (hB x)])
  rw [hR]
  have hm : Measurable (fun y => ∫ s, F (y,s) ∂κ y) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hi : Integrable (fun x => ∫ s, F (u x,s) ∂κ (u x)) P := by
    refine Integrable.of_bound (hm.comp hu).aestronglyMeasurable ((2*B)^2)
      (Filter.Eventually.of_forall fun x => ?_)
    refine (abs_integral_le_integral_abs).trans ?_
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall fun s => hFb (u x,s))).trans (by simp)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hi
    (Filter.Eventually.of_forall fun x => ?_)
  have hci : Integrable c (κ (u x)) :=
    Integrable.of_bound hc.aestronglyMeasurable B (Filter.Eventually.of_forall hcB)
  have hf : MemLp (fun s => c s-g (u x)) 2 (κ (u x)) :=
    MemLp.of_bound (hc.sub_const _).aestronglyMeasurable (2*B) (Filter.Eventually.of_forall
      fun s => by
        rw [Real.norm_eq_abs]
        have := abs_sub (c s) (g (u x)); have := hcB s; have := hgB (u x); linarith)
  have h₁ := abs_integral_mul_le hf (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at h₁
  have h₂ : (∫ s, (c s-g (u x)) ∂κ (u x)) = condMean S u P B (u x)-g (u x) := by
    rw [integral_sub hci (integrable_const _)]
    simp [condMean,c,κ]
  rw [h₂] at h₁
  change (condMean S u P B (u x)-g (u x))^2 ≤ ∫ s, (c s-g (u x))^2 ∂κ (u x)
  rw [← sq_abs]
  exact (Real.le_sqrt (abs_nonneg _) (integral_nonneg fun s => sq_nonneg _)).mp h₁
end

end WindowPair
