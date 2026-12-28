module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Joined.G4Half.Ball
public import Joined.G4Half.Contact
public import Joined.PriceNoiseDensity

@[expose] public section

/-! From functions to sets: compact sets without a weighted zero tuple. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Compact sets without a zero tuple stay without one after a small enlargement. -/
lemma exists_gap {ι : Type*} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 < l i) {K : ι → Set E}
    (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty)
    (h : ∀ x : ι → E, (∀ i, x i ∈ K i) → ∑ i, l i • x i ≠ 0) :
    ∃ δ > 0, ∀ x : ι → E, ∑ i, l i • x i = 0 → ∃ i, δ ≤ Metric.infDist (x i) (K i) := by
  have hP : IsCompact (Set.pi univ K) := isCompact_univ_pi hK
  have hPn : (Set.pi univ K).Nonempty := univ_pi_nonempty_iff.2 hne
  have hcont : Continuous fun x : ι → E ↦ ‖∑ i, l i • x i‖ := by fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ := hP.exists_isMinOn hPn hcont.continuousOn
  set k := ‖∑ i, l i • x₀ i‖ with hk
  have hk0 : 0 < k := norm_pos_iff.2 (h x₀ fun i ↦ hx₀ i (mem_univ i))
  set L := ∑ i, l i with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ (hl i).le
  refine ⟨k / (L + 1), by positivity, fun x hx ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, ∃ y ∈ K i, dist (x i) y < k / (L + 1) := fun i ↦
    (Metric.infDist_lt_iff (hne i)).1 (hcon i)
  choose y hy hd using h1
  have h2 : k ≤ ‖∑ i, l i • y i‖ := hmin (fun i _ ↦ hy i)
  have h3 : ∑ i, l i • y i = ∑ i, l i • (y i - x i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hx, sub_zero]
  have h4 : ‖∑ i, l i • (y i - x i)‖ ≤ ∑ i, l i * (k / (L + 1)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, norm_eq_abs, abs_of_pos (hl i)]
    refine mul_le_mul_of_nonneg_left ?_ (hl i).le
    rw [← dist_eq_norm, dist_comm]; exact (hd i).le
  rw [← Finset.sum_mul, ← hL] at h4
  have h5 : L * (k / (L + 1)) < k := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  rw [h3] at h2
  linarith

/-- **Weighted half bound for compact sets.** -/
theorem compact_sum_nonpos {ι κ : Type*} [Fintype ι] [Fintype κ] {l : ι → ℝ} (hl : ∀ i, 0 < l i)
    {c : κ → ι → ℝ} (hc : ∀ k, ∑ i, l i * c k i = 0) (hc1 : ∀ i, ∑ k, c k i ^ 2 = 1)
    {K : ι → Set E} (hK : ∀ i, IsCompact (K i))
    (h : ∀ x : ι → E, (∀ i, x i ∈ K i) → ∑ i, l i • x i ≠ 0)
    {a : ι → ℝ} (ha : ∀ i, Phi (a i) < (stdGaussian E).real (K i)) :
    ∑ i, l i * a i ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hne : ∀ i, (K i).Nonempty := by
    intro i
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have := ha i
    rw [hcon, measureReal_empty] at this
    exact absurd this (not_lt.2 (Phi_pos _).le)
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hl hK hne h
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min l
  set L := ∑ i, l i with hL
  have hL1 : l i₀ ≤ L := Finset.single_le_sum (fun j _ ↦ (hl j).le) (Finset.mem_univ i₀)
  have hL0 : 0 < L := (hl i₀).trans_le hL1
  set q := l i₀ / L with hq
  have hq0 : 0 < q := div_pos (hl i₀) hL0
  have hq1 : q ≤ 1 := (div_le_one hL0).2 hL1
  have hqL : q * L = l i₀ := by rw [hq]; field_simp
  -- a large height
  have hlim : ∀ i, ∀ᶠ M : ℝ in atTop, Phi (a i) < Phi (q * M) * (stdGaussian E).real (K i) := by
    intro i
    have h1 : Tendsto (fun M : ℝ ↦ Phi (q * M) * (stdGaussian E).real (K i)) atTop
        (𝓝 (1 * (stdGaussian E).real (K i))) :=
      (tendsto_Phi_atTop.comp (tendsto_id.const_mul_atTop hq0)).mul_const _
    rw [one_mul] at h1
    exact h1.eventually (lt_mem_nhds (ha i))
  obtain ⟨M, hMa, hM0⟩ := ((eventually_all.2 hlim).and (eventually_gt_atTop 0)).exists
  let θ : ι → E → ℝ := fun i y ↦ max 0 (1 - Metric.infDist y (K i) / δ)
  have hθ0 : ∀ i y, 0 ≤ θ i y := fun i y ↦ le_max_left _ _
  have hθ1 : ∀ i y, θ i y ≤ 1 := fun i y ↦ max_le zero_le_one (by
    have := div_nonneg (Metric.infDist_nonneg (x := y) (s := K i)) hδ.le
    linarith)
  have hθK : ∀ i, ∀ y ∈ K i, θ i y = 1 := by
    intro i y hy
    simp [θ, Metric.infDist_zero_of_mem hy]
  have hθc : ∀ i, Continuous (θ i) := by
    intro i
    have := Metric.continuous_infDist_pt (K i)
    fun_prop
  let u : ι → E → ℝ := fun i y ↦ -M + (1 + q) * M * θ i y
  have hu0 : ∀ i y, -M ≤ u i y := by
    intro i y; have := hθ0 i y; simp only [u]
    have : 0 ≤ (1 + q) * M * θ i y := by positivity
    linarith
  have hu1 : ∀ i y, u i y ≤ q * M := by
    intro i y
    have : (1 + q) * M * θ i y ≤ (1 + q) * M * 1 :=
      mul_le_mul_of_nonneg_left (hθ1 i y) (by positivity)
    simp only [u]; linarith
  have key := score_sum_nonpos (E := E) hl hc hc1 (f := fun i y ↦ Phi (u i y)) (m := Phi (-M))
    (fun i ↦ continuous_Phi.comp (by have := hθc i; fun_prop)) (Phi_pos _)
    (fun i y ↦ strictMono_Phi.monotone (hu0 i y))
    (fun i y ↦ by
      rw [← Phi_neg, neg_neg]
      exact strictMono_Phi.monotone ((hu1 i y).trans (by nlinarith)))
    (by
      intro x hx
      obtain ⟨j, hj⟩ := hgap x hx
      simp only [probit_Phi]
      have hθj : θ j (x j) = 0 := by
        have : 1 ≤ Metric.infDist (x j) (K j) / δ := (one_le_div hδ).2 hj
        exact max_eq_left (by linarith)
      have h1 := Finset.single_le_sum (f := fun i ↦ l i * (q * M - u i (x i)))
        (fun i _ ↦ mul_nonneg (hl i).le (by linarith [hu1 i (x i)])) (Finset.mem_univ j)
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hL] at h1
      have h2 : u j (x j) = -M := by simp [u, hθj]
      rw [h2] at h1
      have h3 : L * (q * M) = l i₀ * M := by rw [← hqL]; ring
      have h4 : l i₀ * M ≤ l j * M := mul_le_mul_of_nonneg_right (hi₀ j) hM0.le
      have h5 : 0 ≤ l j * (q * M) := by have := hl j; positivity
      linarith)
  refine le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hl i).le) key
  have hfm : Measurable (fun y ↦ Phi (u i y)) :=
    (continuous_Phi.comp (by have := hθc i; fun_prop)).measurable
  have hmono : Phi (-M) ≤ Phi (q * M) := strictMono_Phi.monotone (by nlinarith)
  have h0 := le_heat hfm (fun y ↦ strictMono_Phi.monotone (hu0 i y))
    (fun y ↦ strictMono_Phi.monotone (hu1 i y)) 1 (0 : E)
  have h1 := heat_le hfm (fun y ↦ strictMono_Phi.monotone (hu0 i y))
    (fun y ↦ strictMono_Phi.monotone (hu1 i y)) 1 (0 : E)
  rw [le_probit_iff ((Phi_pos _).trans_le h0) (h1.trans_lt (Phi_lt_one _))]
  refine (hMa i).le.trans ?_
  have hKm : MeasurableSet (K i) := (hK i).measurableSet
  have h2 : Phi (q * M) * (stdGaussian E).real (K i) =
      ∫ z, (K i).indicator (fun _ ↦ Phi (q * M)) z ∂(stdGaussian E) := by
    rw [integral_indicator_const _ hKm, smul_eq_mul, mul_comm]
  rw [h2, heat]
  refine integral_mono ((integrable_const _).indicator hKm)
    (integrable_shift hfm (fun y ↦ strictMono_Phi.monotone (hu0 i y))
      (fun y ↦ strictMono_Phi.monotone (hu1 i y)) 1 0) fun z ↦ ?_
  simp only [sqrt_one, one_smul, zero_add]
  by_cases hz : z ∈ K i
  · rw [indicator_of_mem hz]
    refine strictMono_Phi.monotone (le_of_eq ?_)
    simp only [u, hθK i z hz]; ring
  · rw [indicator_of_notMem hz]; exact (Phi_pos _).le

end HalfBound
