module

public import Joined.G4Half.Calculus
public import Joined.G4Half.HeatCont
public import Joined.PriceNoiseDensity

@[expose] public section

/-! A linear maximum principle: if `Ψ ≥ 0` satisfies `Ψ_s + Δ Ψ / 2 ≤ 0` on `[0, s₁)`,
then `E Ψ(s₁, √s₁ G) ≤ Ψ(0, 0)`. No growth condition is needed. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Supersolution of the backward heat equation at the point `(s, x)`. -/
def Super {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (Ψ : ℝ → E → ℝ) (s : ℝ) (x : E) :
    Prop :=
  ∃ (t' : ℝ) (p : ι → ℝ → ℝ) (q : ι → ℝ), HasDerivAt (fun s ↦ Ψ s x) t' s ∧
    (∀ j t, HasDerivAt (fun t : ℝ ↦ Ψ s (x + t • b j)) (p j t) t) ∧
    (∀ j, HasDerivAt (p j) (q j) 0) ∧ t' + (∑ j, q j) / 2 ≤ 0

lemma compare_bounded {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {s₁ : ℝ}
    (hs₁ : 0 ≤ s₁) {Ψ : ℝ → E → ℝ}
    (hc : ContinuousOn (fun p : ℝ × E ↦ Ψ p.1 p.2) (Icc 0 s₁ ×ˢ univ))
    (h0 : ∀ s ∈ Icc 0 s₁, ∀ x, 0 ≤ Ψ s x) (hS : ∀ s ∈ Ico 0 s₁, ∀ x, Super b Ψ s x)
    {k : E → ℝ} (hk : Continuous k) {T : ℝ} (hk0 : ∀ x, 0 ≤ k x) (hkT : ∀ x, k x ≤ T)
    (hkΨ : ∀ x, k x ≤ Ψ s₁ x) : heat k s₁ 0 ≤ Ψ 0 0 := by
  by_contra hcon
  push Not at hcon
  have hT : 0 ≤ T := (hk0 0).trans (hkT 0)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set ε : ℝ := (heat k s₁ 0 - Ψ 0 0) / (2 * ((n + 1) * s₁ + 1)) with hε
  have hden : 0 < 2 * ((n + 1) * s₁ + 1) := by positivity
  have hε0 : 0 < ε := div_pos (by linarith) hden
  have hεd : ε * (2 * ((n + 1) * s₁ + 1)) = heat k s₁ 0 - Ψ 0 0 := by
    rw [hε]; field_simp
  let D : ℝ × E → ℝ := fun p ↦ heat k (s₁ - p.1) p.2 - Ψ p.1 p.2 -
    ε * (‖p.2‖ ^ 2 + (n + 1) * (s₁ - p.1))
  have hK : Continuous fun p : ℝ × E ↦ heat k (s₁ - p.1) p.2 :=
    (continuous_heat hk hk0 hkT).comp
      (by fun_prop : Continuous fun p : ℝ × E ↦ (s₁ - p.1, p.2))
  have hD : ContinuousOn D (Icc 0 s₁ ×ˢ univ) := by
    refine (hK.continuousOn.sub hc).sub (Continuous.continuousOn ?_)
    fun_prop
  have h0S : ((0 : ℝ), (0 : E)) ∈ Icc 0 s₁ ×ˢ (univ : Set E) := ⟨⟨le_rfl, hs₁⟩, mem_univ _⟩
  have hD0 : 0 < D (0, 0) := by
    simp only [D, sub_zero, norm_zero]
    have : 0 ≤ (n + 1) * s₁ := by positivity
    nlinarith
  obtain ⟨⟨s, x⟩, hp, hmax⟩ := exists_max_of_bounded (R := s₁ + √(T / ε))
    (isClosed_Icc.prod isClosed_univ) hD h0S (by
      intro p hp h
      have h1 := hD0.trans_le h
      have h2 : heat k (s₁ - p.1) p.2 ≤ T := heat_le hk.measurable hk0 hkT _ _
      have h3 := h0 p.1 hp.1 p.2
      have h4 : 0 ≤ ε * ((n + 1) * (s₁ - p.1)) := by
        have := hp.1.2; have : 0 ≤ s₁ - p.1 := by linarith
        positivity
      simp only [D] at h1
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_eq_abs, abs_of_nonneg hp.1.1]
        linarith [hp.1.2, sqrt_nonneg (T / ε)]
      · refine le_trans ?_ (le_add_of_nonneg_left hs₁)
        refine le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ hε0]; linarith)
  have hpos := hD0.trans_le (hmax _ h0S)
  have hs0 : 0 ≤ s := hp.1.1
  have hs : s < s₁ := by
    refine lt_of_le_of_ne hp.1.2 fun h ↦ ?_
    have : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
    simp only [D, h, sub_self, heat_zero, mul_zero, add_zero] at hpos
    linarith [hkΨ x]
  obtain ⟨t', p, q, ht, hq, hq2, hle⟩ := hS s ⟨hs0, hs⟩ x
  have hss : 0 < s₁ - s := by linarith
  have h1 : ε * (n + 1) ≤ t' + (∑ j, D2 k (s₁ - s) x (b j)) / 2 := by
    have h2 : HasDerivAt (fun s ↦ heat k (s₁ - s) x)
        (-((∑ j, D2 k (s₁ - s) x (b j)) / 2)) s := by
      have := (hasDerivAt_heat_time hk.measurable hk0 hkT b hss x).comp_const_sub s₁ s
      exact this
    have h3 : HasDerivAt (fun s : ℝ ↦ ε * (‖x‖ ^ 2 + (n + 1) * (s₁ - s))) (-(ε * (n + 1))) s := by
      have := ((((hasDerivAt_id s).const_sub s₁).const_mul (n + 1)).const_add (‖x‖ ^ 2)).const_mul ε
      refine this.congr_deriv ?_
      ring
    have h4 := deriv_nonpos_of_right_max ((h2.sub ht).sub h3) hs fun u hu ↦
      hmax (u, x) ⟨⟨hs0.trans hu.1.le, hu.2.le⟩, mem_univ _⟩
    linarith
  have h5 : ∀ j, D2 k (s₁ - s) x (b j) - q j ≤ 2 * ε := by
    intro j
    have h6 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ heat k (s₁ - s) (x + t • b j) - Ψ s (x + t • b j) -
        ε * (‖x + t • b j‖ ^ 2 + (n + 1) * (s₁ - s)))
        (D1 k (s₁ - s) (x + t • b j) (b j) - p j t - ε * (2 * ⟪x, b j⟫ + 2 * t)) t := by
      intro t
      refine ((hasDerivAt_heat hk.measurable hk0 hkT hss x (b j) t).sub (hq j t)).sub ?_
      have e : (fun t : ℝ ↦ ε * (‖x + t • b j‖ ^ 2 + (n + 1) * (s₁ - s))) =
          fun t ↦ ε * ((‖x‖ ^ 2 + (n + 1) * (s₁ - s)) + 2 * ⟪x, b j⟫ * t + t ^ 2) := by
        funext t
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs,
          b.norm_eq_one]
        ring
      rw [e]
      have := (((hasDerivAt_id t).const_mul (2 * ⟪x, b j⟫)).const_add
        (‖x‖ ^ 2 + (n + 1) * (s₁ - s))).add (hasDerivAt_pow 2 t)
      refine (this.const_mul ε).congr_deriv ?_
      simp
    have h7 : HasDerivAt (fun t : ℝ ↦ D1 k (s₁ - s) (x + t • b j) (b j) - p j t -
        ε * (2 * ⟪x, b j⟫ + 2 * t)) (D2 k (s₁ - s) x (b j) - q j - ε * 2) 0 := by
      refine ((hasDerivAt_D1 hk.measurable hk0 hkT hss x (b j)).sub (hq2 j)).sub
        (HasDerivAt.const_mul ε ?_)
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * ⟪x, b j⟫)
    have := second_deriv_nonpos h6 h7 fun t ↦ by
      have := hmax (s, x + t • b j) ⟨hp.1, mem_univ _⟩
      simpa [D] using this
    linarith
  have h8 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h5 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at h8
  linarith

/-- **Comparison.** -/
theorem compare {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {s₁ : ℝ}
    (hs₁ : 0 ≤ s₁) {Ψ : ℝ → E → ℝ}
    (hc : ContinuousOn (fun p : ℝ × E ↦ Ψ p.1 p.2) (Icc 0 s₁ ×ˢ univ))
    (h0 : ∀ s ∈ Icc 0 s₁, ∀ x, 0 ≤ Ψ s x) (hS : ∀ s ∈ Ico 0 s₁, ∀ x, Super b Ψ s x) :
    Integrable (fun z ↦ Ψ s₁ (√s₁ • z)) (stdGaussian E) ∧
      ∫ z, Ψ s₁ (√s₁ • z) ∂(stdGaussian E) ≤ Ψ 0 0 := by
  have hs1 : s₁ ∈ Icc 0 s₁ := ⟨hs₁, le_rfl⟩
  have hΨc : Continuous (Ψ s₁) := by
    have h1 : ContinuousOn (Ψ s₁) univ :=
      hc.comp (f := fun x : E ↦ (s₁, x)) (by fun_prop) fun x _ ↦ ⟨hs1, mem_univ _⟩
    exact continuousOn_univ.1 h1
  have hg0 : ∀ z, 0 ≤ Ψ s₁ (√s₁ • z) := fun z ↦ h0 _ hs1 _
  have h00 : 0 ≤ Ψ 0 0 := h0 0 ⟨le_rfl, hs₁⟩ 0
  have hgc : Continuous fun z ↦ Ψ s₁ (√s₁ • z) := hΨc.comp (by fun_prop)
  have hb : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal (min (Ψ s₁ (√s₁ • z)) n) ∂(stdGaussian E) ≤
      ENNReal.ofReal (Ψ 0 0) := by
    intro n
    have h1 := compare_bounded b hs₁ hc h0 hS (k := fun x ↦ min (Ψ s₁ x) n) (T := n)
      (hΨc.min continuous_const) (fun x ↦ le_min (h0 _ hs1 _) (Nat.cast_nonneg n))
      (fun x ↦ min_le_right _ _) fun x ↦ min_le_left _ _
    have hi := integrable_shift (f := fun x ↦ min (Ψ s₁ x) n)
      (hΨc.min continuous_const).measurable (fun x ↦ le_min (h0 _ hs1 _) (Nat.cast_nonneg n))
      (fun x ↦ min_le_right _ _) s₁ (0 : E)
    simp only [heat, zero_add] at h1 hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z ↦ le_min (hg0 z) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal h1
  have hl : ∫⁻ z, ENNReal.ofReal (Ψ s₁ (√s₁ • z)) ∂(stdGaussian E) ≤ ENNReal.ofReal (Ψ 0 0) := by
    have e : ∀ z, ENNReal.ofReal (Ψ s₁ (√s₁ • z)) =
        liminf (fun n : ℕ ↦ ENNReal.ofReal (min (Ψ s₁ (√s₁ • z)) n)) atTop := by
      intro z
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [eventually_ge_atTop ⌈Ψ s₁ (√s₁ • z)⌉₊] with n hn
      rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]
    simp_rw [e]
    refine (lintegral_liminf_le fun n ↦ ?_).trans ?_
    · exact (hgc.min continuous_const).measurable.ennreal_ofReal
    · exact liminf_le_of_le (by isBoundedDefault) fun b hb' ↦ by
        obtain ⟨n, hn⟩ := hb'.exists
        exact hn.trans (hb n)
  have hi : Integrable (fun z ↦ Ψ s₁ (√s₁ • z)) (stdGaussian E) := by
    refine ⟨hgc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff h00, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall hg0)]
  exact hl

end HalfBound
