module

public import Joined.G4Half.ContactAux
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The contact argument: a weighted inequality for scores on the plane
`∑ λ_i x_i = 0` is preserved by Gaussian averages. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1600000 in
/-- **Functional form of the half bound.** `c` lists directions in the plane whose
squares sum to one in every place. -/
theorem score_sum_nonpos {ι κ : Type*} [Fintype ι] [Fintype κ] {l : ι → ℝ} (hl : ∀ i, 0 < l i)
    {c : κ → ι → ℝ} (hc : ∀ k, ∑ i, l i * c k i = 0) (hc1 : ∀ i, ∑ k, c k i ^ 2 = 1)
    {f : ι → E → ℝ} (hf : ∀ i, Continuous (f i)) {m : ℝ} (hm : 0 < m)
    (hm0 : ∀ i y, m ≤ f i y) (hm1 : ∀ i y, f i y ≤ 1 - m)
    (hyp : ∀ x : ι → E, ∑ i, l i • x i = 0 → ∑ i, l i * probit (f i (x i)) ≤ 0) :
    ∑ i, l i * probit (heat (f i) 1 0) ≤ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hcon
  obtain ⟨i₀⟩ := hne
  have hm2 : m ≤ 1 - m := (hm0 i₀ 0).trans (hm1 i₀ 0)
  have hfm : ∀ i, Measurable (f i) := fun i ↦ (hf i).measurable
  have hf0 : ∀ i y, 0 ≤ f i y := fun i y ↦ hm.le.trans (hm0 i y)
  have hf1 : ∀ i y, f i y ≤ 1 := fun i y ↦ (hm1 i y).trans (by linarith)
  have hh0 : ∀ i s x, m ≤ heat (f i) s x := fun i s x ↦ le_heat (hfm i) (hm0 i) (hm1 i) s x
  have hh1 : ∀ i s x, heat (f i) s x ≤ 1 - m := fun i s x ↦ heat_le (hfm i) (hm0 i) (hm1 i) s x
  have hp0 : ∀ i s x, 0 < heat (f i) s x := fun i s x ↦ hm.trans_le (hh0 i s x)
  have hp1 : ∀ i s x, heat (f i) s x < 1 := fun i s x ↦ (hh1 i s x).trans_lt (by linarith)
  set M : ℝ := -probit m with hM
  have hVM : ∀ i s x, |V (f i) s x| ≤ M := by
    intro i s x
    have a1 : probit m ≤ V (f i) s x := by
      rw [V, le_probit_iff (hp0 i s x) (hp1 i s x), Phi_probit hm (by linarith)]
      exact hh0 i s x
    have a2 : V (f i) s x ≤ -probit m := by
      rw [← probit_neg hm (by linarith), V, probit_le_iff (hp0 i s x) (hp1 i s x),
        Phi_probit (by linarith) (by linarith)]
      exact hh1 i s x
    exact abs_le.2 ⟨by linarith, a2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hVM i₀ 0 0)
  -- constants
  set η : ℝ := (∑ i, l i * probit (heat (f i) 1 0)) / 4 with hη
  have hη0 : 0 < η := by positivity
  let b := stdOrthonormalBasis ℝ E
  set n : ℝ := (Fintype.card ι : ℝ)
  set d : ℝ := (finrank ℝ E : ℝ)
  set A : ℝ := M * ∑ i, l i with hA
  have hLs : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ ↦ (hl i).le
  have hA0 : 0 ≤ A := mul_nonneg hM0 hLs
  set L : ℝ := ∑ i, (1 / l i) ^ 2
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  set C : ℝ := (∑ i, (l i * M) ^ 2) / η + M * ∑ i, l i with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ ∑ i, (l i * M) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  have hn0 : 0 ≤ n := by positivity
  have hd0 : 0 ≤ d := by positivity
  set T : ℝ := 2 * n * d + 8 * C * L * (1 + n) * A
  have hT0 : 0 ≤ T := by positivity
  set ε : ℝ := η / (T + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεT : ε * T < 2 * η := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- the function
  let W : ℝ → (ι → E) → ℝ := fun s x ↦ ∑ i, l i * V (f i) s (x i)
  have hWA : ∀ s x, W s x ≤ A := by
    intro s x
    rw [hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [(abs_le.1 (hVM i s (x i))).2, hl i]
  let Ψ : ℝ × (ι → E) → ℝ := fun p ↦ W p.1 p.2 - η * (1 + p.1) - ε * ∑ i, ‖p.2 i‖ ^ 2
  let S : Set (ℝ × (ι → E)) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ∑ i, l i • p.2 i = 0}
  have hS : IsClosed S := by
    have h1 : IsClosed {p : ℝ × (ι → E) | p.1 ∈ Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_fst
    have h : Continuous fun p : ℝ × (ι → E) ↦ ∑ i, l i • p.2 i := by fun_prop
    have h2 : IsClosed {p : ℝ × (ι → E) | ∑ i, l i • p.2 i = 0} := isClosed_eq h continuous_const
    exact h1.inter h2
  have hVc : ∀ i, Continuous fun p : ℝ × E ↦ V (f i) p.1 p.2 := by
    intro i
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have h1 : ContinuousAt (fun p : ℝ × E ↦ heat (f i) p.1 p.2) p :=
      (continuous_heat (hf i) (hm0 i) (hm1 i)).continuousAt
    have h2 : ContinuousAt probit (heat (f i) p.1 p.2) :=
      continuousAt_probit (hp0 i p.1 p.2) (hp1 i p.1 p.2)
    exact h2.comp_of_eq h1 rfl
  have hΨ : Continuous Ψ := by
    have : ∀ i, Continuous fun p : ℝ × (ι → E) ↦ V (f i) p.1 (p.2 i) := fun i ↦
      (hVc i).comp (by fun_prop : Continuous fun p : ℝ × (ι → E) ↦ (p.1, p.2 i))
    simp only [Ψ, W]
    fun_prop
  have h0S : ((1 : ℝ), (0 : ι → E)) ∈ S := by simp [S]
  have hΨ0 : 0 < Ψ (1, 0) := by
    simp only [Ψ, W, V, Pi.zero_apply, norm_zero]
    rw [show (∑ i, l i * probit (heat (f i) 1 0)) = 4 * η by rw [hη]; ring]
    simp; linarith
  have hsq : ∀ p ∈ S, 0 < Ψ p → ε * ∑ i, ‖p.2 i‖ ^ 2 ≤ A := by
    intro p hp h
    have := hWA p.1 p.2
    have h3 : 0 ≤ η * (1 + p.1) := by have := hp.1.1; positivity
    simp only [Ψ] at h; linarith
  obtain ⟨⟨s, x⟩, hpS, hmax⟩ := exists_max_of_bounded (R := 1 + √(A / ε)) hS hΨ.continuousOn h0S
    (by
      intro p hp h
      have h1 := hsq p hp (hΨ0.trans_le h)
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_eq_abs, abs_of_nonneg hp.1.1]
        linarith [hp.1.2, sqrt_nonneg (A / ε)]
      · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i ↦ ?_
        refine le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ hε0]
        have := Finset.single_le_sum (f := fun i ↦ ‖p.2 i‖ ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
        have h2 := mul_le_mul_of_nonneg_left this hε0.le
        linarith)
  have hpos : 0 < Ψ (s, x) := hΨ0.trans_le (hmax _ h0S)
  have hx0 : ∑ i, l i • x i = 0 := hpS.2
  have hX := hsq _ hpS hpos
  simp only at hX
  have hs1 : s ≤ 1 := hpS.1.2
  have hs : 0 < s := by
    rcases hpS.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hyp x hx0
      simp only at h
      simp only [Ψ, W, V, ← h, heat_zero] at hpos
      have : 0 ≤ ε * ∑ i, ‖x i‖ ^ 2 := by positivity
      linarith
  have hWη : η ≤ ∑ i, l i * V (f i) s (x i) := by
    have h3 : 0 ≤ ε * ∑ i, ‖x i‖ ^ 2 := by positivity
    have h4 : 0 ≤ η * s := by positivity
    simp only [Ψ, W] at hpos; linarith
  -- time derivative
  have ht : η ≤ ∑ i, l i * ((∑ j, V2 (f i) s (x i) (b j) -
      V (f i) s (x i) * ∑ j, G (f i) s (x i) (b j) ^ 2) / 2) := by
    have h1 : HasDerivAt (fun s ↦ Ψ (s, x)) ((∑ i, l i * ((∑ j, V2 (f i) s (x i) (b j) -
      V (f i) s (x i) * ∑ j, G (f i) s (x i) (b j) ^ 2) / 2)) - η) s := by
      have h2 : HasDerivAt (fun s ↦ W s x) _ s := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasDerivAt_V_time (hfm i) (hf0 i) (hf1 i) b hs (hp0 i s (x i)) (hp1 i s (x i))).const_mul
          (l i)
      have h3 : HasDerivAt (fun s : ℝ ↦ η * (1 + s)) η s := by
        simpa using ((hasDerivAt_id s).const_add 1).const_mul η
      exact ((h2.sub h3).sub_const (ε * ∑ i, ‖x i‖ ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have := deriv_nonneg_of_left_max h1 hs fun u hu ↦
      hmax (u, x) ⟨⟨hu.1.le, hu.2.le.trans hs1⟩, hx0⟩
    linarith
  -- space derivatives
  have hline : LineFacts l f s ε x := by
    refine lineFacts hfm hf0 hf1 (fun i ↦ hp0 i s) (fun i ↦ hp1 i s) hs fun y hy t ↦ ?_
    have h1 : ∑ i, l i • (x i + t • y i) = 0 := by
      simp only [smul_add, Finset.sum_add_distrib, hx0, zero_add, smul_comm _ t,
        ← Finset.smul_sum, hy, smul_zero]
    have h2 := hmax (s, fun i ↦ x i + t • y i) ⟨hpS.1, h1⟩
    simp only [Ψ, W] at h2
    linarith
  -- second derivatives, summed
  have hsec : ∑ i, l i * ∑ j, V2 (f i) s (x i) (b j) ≤ 2 * ε * (n * d) :=
    second_sum b hc hc1 hline
  -- first derivatives almost agree
  let δ : Fin (finrank ℝ E) → ι → ℝ := fun j i ↦ G (f i) s (x i) (b j) - G (f i₀) s (x i₀) (b j)
  have hδ : ∀ j i, δ j i = 2 * ε * (⟪x i, b j⟫ / l i - ⟪x i₀, b j⟫ / l i₀) :=
    fun j i ↦ first_diff hl b i₀ hline j i
  have hδ2 : ∑ j, ∑ i, δ j i ^ 2 ≤ 8 * ε * L * (1 + n) * A := first_diff_sum b i₀ hδ hε0 hX
  have hfirst : -(∑ i, l i * (V (f i) s (x i) * ∑ j, G (f i) s (x i) (b j) ^ 2)) ≤
      C * ∑ j, ∑ i, δ j i ^ 2 := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      contact_algebra (δ := δ j) (a := G (f i₀) s (x i₀) (b j)) hl (fun i ↦ hVM i s (x i)) hη0 hWη
    rw [← Finset.mul_sum, Finset.sum_neg_distrib] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [δ, add_sub_cancel, Finset.mul_sum, mul_assoc]
  have hsplit : ∑ i, l i * ((∑ j, V2 (f i) s (x i) (b j) -
      V (f i) s (x i) * ∑ j, G (f i) s (x i) (b j) ^ 2) / 2) =
      ((∑ i, l i * ∑ j, V2 (f i) s (x i) (b j)) -
        ∑ i, l i * (V (f i) s (x i) * ∑ j, G (f i) s (x i) (b j) ^ 2)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit] at ht
  have h9 := mul_le_mul_of_nonneg_left hδ2 hC0
  have h10 : ε * T = 2 * ε * (n * d) + C * (8 * ε * L * (1 + n) * A) := by simp only [T]; ring
  linarith

end HalfBound
