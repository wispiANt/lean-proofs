module

public import Joined.ContrastMixture
public import Joined.GaussianPair
public import Joined.GaussianVariance
public import Joined.Mean.Profile
public import Joined.SmoothParts

@[expose] public section

/-! Gaussian averages over the partner score in §33.2: tails, and the mass of the contrast
weight with the exact factor of 32.1. -/

open MeasureTheory ProbabilityTheory Window Window.Pairs
open scoped NNReal

namespace WindowMean

/-- The mean over the partner score, `Y ~ N(-a x, σ²)`. -/
noncomputable def partnerMean (σ a x : ℝ) (f : ℝ → ℝ) : ℝ := gaussianMean σ fun t => f (-a*x+t)

theorem partner_integrable {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (σ m : ℝ) : Integrable (fun z => f (m+σ*z)) (gaussianReal 0 1) :=
  Integrable.of_bound (by fun_prop : Continuous fun z => f (m+σ*z)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z => hM _)

/-- A function between 0 and 1 which vanishes within `u` of the mean. -/
theorem partner_tail {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) {σ a x u s : ℝ} (hs : 0 ≤ s)
    (hz : ∀ y, |y+a*x| < u → f y = 0) :
    partnerMean σ a x f ≤ 2*Real.exp (s^2*σ^2/2-s*u) := by
  have hi (k : ℝ) : Integrable (fun z => Real.exp (k*z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal k
  have hm (k : ℝ) : ∫ z, Real.exp (k*z) ∂gaussianReal 0 1 = Real.exp (k^2/2) := by
    have := (mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1)
      (by simp) k)
    simp only [mgf,id] at this
    rw [this]; norm_num
  unfold partnerMean gaussianMean
  calc _ ≤ ∫ z, Real.exp (-(s*u))*(Real.exp (s*σ*z)+Real.exp (-(s*σ)*z)) ∂gaussianReal 0 1 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (hf _).1)
          (((hi _).add (hi _)).const_mul _) (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        by_cases h : |σ*z| < u
        · rw [hz _ (by rwa [show -a*x+σ*z+a*x = σ*z by ring])]; positivity
        · refine (hf _).2.trans ?_
          rw [not_lt] at h
          have h₁ : Real.exp (s*u) ≤ Real.exp (s*σ*z)+Real.exp (-(s*σ)*z) := by
            rcases abs_choice (σ*z) with e | e <;> rw [e] at h
            · have : Real.exp (s*u) ≤ Real.exp (s*σ*z) :=
                Real.exp_le_exp.mpr (by rw [mul_assoc]; gcongr)
              linarith [Real.exp_pos (-(s*σ)*z)]
            · have : Real.exp (s*u) ≤ Real.exp (-(s*σ)*z) :=
                Real.exp_le_exp.mpr (by rw [show -(s*σ)*z = s*-(σ*z) by ring]; gcongr)
              linarith [Real.exp_pos (s*σ*z)]
          calc (1:ℝ) = Real.exp (-(s*u))*Real.exp (s*u) := by rw [← Real.exp_add]; simp
            _ ≤ _ := by gcongr
    _ = _ := by
      rw [integral_const_mul,integral_add (hi _) (hi _),hm,hm,
        show (-(s*σ))^2 = (s*σ)^2 by ring,← two_mul,mul_left_comm,← Real.exp_add]
      ring_nf

theorem partner_mono {f g : ℝ → ℝ} {σ a x M N : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (h : ∀ y, f y ≤ g y) :
    partnerMean σ a x f ≤ partnerMean σ a x g :=
  integral_mono (partner_integrable hf hM σ _) (partner_integrable hg hN σ _) fun _ => h _

theorem partner_sub {f g : ℝ → ℝ} {σ a x M N : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) :
    partnerMean σ a x (fun y => f y-g y) = partnerMean σ a x f-partnerMean σ a x g :=
  integral_sub (partner_integrable hf hM σ _) (partner_integrable hg hN σ _)

theorem partner_const_mul (σ a x k : ℝ) (f : ℝ → ℝ) :
    partnerMean σ a x (fun y => k*f y) = k*partnerMean σ a x f := integral_const_mul _ _

/-- The standard deviation of the partner score. -/
noncomputable def partnerScale (a : ℝ) (v : ℝ≥0) : ℝ := Real.sqrt ((1-a^2)*(v:ℝ))

theorem partnerScale_sq {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (v : ℝ≥0) :
    0 ≤ (1-a^2)*(v:ℝ) ∧ partnerScale a v^2 = (1-a^2)*(v:ℝ) ∧ partnerScale a v^2 ≤ v := by
  have h : 0 ≤ 1-a^2 := by nlinarith
  have h₀ : 0 ≤ (1-a^2)*(v:ℝ) := mul_nonneg h v.coe_nonneg
  have e : partnerScale a v^2 = (1-a^2)*(v:ℝ) := Real.sq_sqrt h₀
  refine ⟨h₀,e,?_⟩
  rw [e]
  exact mul_le_of_le_one_left v.coe_nonneg (by nlinarith [sq_nonneg a])

/-- **32.1** as a mean over the partner score. -/
theorem partner_contrast {a d : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hd : 0 < d)
    (hB : 0 < pairDenominator a d v) (x : ℝ) :
    partnerMean (partnerScale a v) a x (fun y => contrastWeight a d v (x-y)) =
      normalizedTilt d v x := by
  obtain ⟨hσ,-,-⟩ := partnerScale_sq ha ha' v
  have hg := (gaussian_pair_marginals a d v ha (by linarith) hd hB).2 x
  have hm : gaussianReal ((1+a)*x) ((1-a^2)*(v:ℝ)).toNNReal =
      (gaussianReal 0 ((1-a^2)*(v:ℝ)).toNNReal).map (fun t => (1+a)*x-t) := by
    rw [gaussianReal_map_const_sub,sub_zero]
  rw [hm,integral_map (by fun_prop) (by unfold contrastWeight; fun_prop)] at hg
  rw [WindowCompare.gaussian_integral_scaled _ (by unfold contrastWeight; fun_prop),
    Real.coe_toNNReal _ hσ] at hg
  unfold partnerMean gaussianMean
  simp_rw [show ∀ t : ℝ, x-(-a*x+t) = (1+a)*x-t from fun t => by ring]
  exact hg

theorem pairDenominator_bounds {a d : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hd : 0 ≤ d)
    (hv : d*(v:ℝ) ≤ 1/32) : 31/32 ≤ pairDenominator a d v ∧ pairDenominator a d v ≤ 5/4 := by
  have h₀ : 0 ≤ d*(v:ℝ) := mul_nonneg hd v.coe_nonneg
  have h₁ : 0 ≤ 1-a^2 := by nlinarith
  unfold pairDenominator
  constructor <;> nlinarith [mul_nonneg h₀ h₁,mul_nonneg h₀ (sq_nonneg a)]

theorem contrast_amplitude {a d : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hd : 0 ≤ d)
    (hv : d*(v:ℝ) ≤ 1/32) :
    0 ≤ Real.sqrt (1+d*contrastVariance a v/pairDenominator a d v) ∧
      Real.sqrt (1+d*contrastVariance a v/pairDenominator a d v) ≤ 2 := by
  obtain ⟨h₁,-⟩ := pairDenominator_bounds ha ha' hd hv
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [Real.sqrt_le_left (by norm_num)]
  have : d*contrastVariance a v/pairDenominator a d v ≤ 1 := by
    rw [div_le_one (by linarith)]
    unfold contrastVariance
    nlinarith [mul_nonneg (mul_nonneg hd v.coe_nonneg) (sub_nonneg.mpr ha')]
  linarith

theorem Jet.sub {K L : ℝ} {W f g : ℝ → ℝ} (hf : Jet K W f) (hg : Jet L W g) :
    Jet (K+L) W (fun x => f x-g x) := by
  obtain ⟨f₁,f₂,f₃,hf⟩ := hf
  obtain ⟨g₁,g₂,g₃,hg⟩ := hg
  refine ⟨fun x => f₁ x-g₁ x,fun x => f₂ x-g₂ x,fun x => f₃ x-g₃ x,fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,a₀,a₁,a₂,a₃⟩ := hf x
  obtain ⟨k₁,k₂,k₃,b₀,b₁,b₂,b₃⟩ := hg x
  have p {u v : ℝ} (hu : |u| ≤ K*W x) (hv : |v| ≤ L*W x) : |u-v| ≤ (K+L)*W x := by
    rw [add_mul]; exact (abs_sub _ _).trans (add_le_add hu hv)
  exact ⟨h₁.sub k₁,h₂.sub k₂,h₃.sub k₃,p a₀ b₀,p a₁ b₁,p a₂ b₂,p a₃ b₃⟩

theorem Jet.const_mul {K : ℝ} {W f : ℝ → ℝ} (hf : Jet K W f) (k : ℝ) :
    Jet (|k| * K) W (fun x => k*f x) := by
  obtain ⟨f₁,f₂,f₃,hf⟩ := hf
  refine ⟨fun x => k*f₁ x,fun x => k*f₂ x,fun x => k*f₃ x,fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,a₀,a₁,a₂,a₃⟩ := hf x
  have p {u : ℝ} (hu : |u| ≤ K*W x) : |k*u| ≤ |k| * K*W x := by
    rw [abs_mul,mul_assoc]; gcongr
  exact ⟨h₁.const_mul k,h₂.const_mul k,h₃.const_mul k,p a₀,p a₁,p a₂,p a₃⟩

/-- The derivative bound of a contrast weight, uniformly in `d ∈ [1,24]` and in `v`. -/
theorem contrast_jet {a d : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hd : 1 ≤ d) (hd' : d ≤ 24)
    (hv : d*(v:ℝ) ≤ 1/32) :
    Jet (200*25^3) (fun t => Real.exp (-(d*t^2/5))) (contrastWeight a d v) := by
  obtain ⟨h₁,h₂⟩ := pairDenominator_bounds ha ha' (by linarith) hv
  obtain ⟨h₃,h₄⟩ := contrast_amplitude ha ha' (by linarith) hv
  set B := pairDenominator a d v
  have hB : 0 < B := by linarith
  have h := (gauss_jet (Q := 25) (by norm_num) (d/B) (by positivity) (by
    rw [div_le_iff₀ hB]; linarith)).const_mul (Real.sqrt (1+d*contrastVariance a v/B))
  have e : (fun t => Real.sqrt (1+d*contrastVariance a v/B)*Real.exp (-(d/B*t^2)/2)) =
      contrastWeight a d v := by
    funext t
    change _ = Real.sqrt (1+d*contrastVariance a v/B)*Real.exp (-(d*t^2)/(2*B))
    congr 2; field_simp
  rw [e] at h
  refine h.mono fun t => ?_
  rw [abs_of_nonneg h₃]
  have : d*t^2/5 ≤ d/B*t^2/4 := by
    have : d/5 ≤ d/B/4 := by
      rw [div_div,div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  calc _ ≤ 2*(100*25^3)*Real.exp (-(d*t^2/5)) := by
        gcongr; linarith
    _ = _ := by ring

/-- The mixture `h_c - κ h_{4c}` with everything used about it. -/
theorem mixture_jet {a c κ : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hc : 1 ≤ c) (hc' : c ≤ 6)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1/4) (hv : 24*(v:ℝ) ≤ 1/32) :
    Jet (400*25^3) (fun t => Real.exp (-(c*t^2/5)))
      (fun t => contrastWeight a c v t-κ*contrastWeight a (4*c) v t) := by
  have hv₀ := v.coe_nonneg
  have h₁ := contrast_jet ha ha' hc (by linarith) (v := v) (by nlinarith)
  have h₂ := contrast_jet ha ha' (d := 4*c) (by linarith) (by linarith) (v := v) (by nlinarith)
  refine (h₁.sub ((h₂.const_mul κ).mono (L := 200*25^3) fun t => ?_)).mono fun t => le_of_eq (by ring)
  rw [abs_of_nonneg hκ]
  have : c*t^2/5 ≤ 4*c*t^2/5 := by have := mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg t); linarith
  calc _ ≤ 1*(200*25^3)*Real.exp (-(c*t^2/5)) := by gcongr; linarith
    _ = _ := by ring

end WindowMean
