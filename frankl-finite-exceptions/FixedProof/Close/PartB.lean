module

public import Joined.G4Half.Ball
public import Joined.G4Half.Calculus
public import Joined.G4Half.Compare
public import Joined.G4Half.Conc
public import Joined.G4Half.Contact
public import Joined.G4Half.ContactAux
public import Joined.G4Half.Family
public import Joined.G4Half.Half
public import Joined.G4Half.HeatCont
public import Joined.G4Half.Iso
public import Joined.G4Half.LinPart
public import Joined.G4Half.NearHalf
public import Joined.G4Half.NearPi
public import Joined.G4Half.NearSuper
public import Joined.G4Half.Nondeg
public import Joined.G4Half.Normal
public import Joined.G4Half.Score
public import Joined.G4Half.ScoreLip
public import Joined.G4Half.SetScore
public import Joined.G4Half.Sets
public import Joined.G4Half.Several
public import Joined.G4Half.Spectral
public import Joined.G4Half.Split
public import Joined.G4Half.SuperAlg
public import Joined.PriceNoiseDecay
public import Joined.PriceNoiseDensity
public import Joined.PriceNoiseHeat
public import Joined.PriceNoisePair
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import FixedProof.Close.Shift
public import FixedProof.Close.HalfDir
public import FixedProof.Close.Discrete
public import Joined.G4Half.Stable

@[expose] public section

/-!
# Theorem 16 for one set of numbers

`part_a` and `part_b` are the two parts of Theorem 16 with explicit errors. The asymptotic choice of the errors is made
in `Close.CloseB`.
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LastClose

open HalfBound (Phi Phi_zero)

variable {r : ℕ}

theorem part_a (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {C s η : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hslack : r * (C * (2 * s + 1)) ≤ x.t / 8) (hrt : 4 * (r : ℝ) ≤ x.t) (hh : ‖tilt x C s‖ ≤ 1)
    {μ : Measure (Finset (Fin x.n) × Eucl x.n)} (hc : IsCoup x μ (errF x.n C s) η) {t : ℕ} (ht : (x.t : ℝ) / 2 ≤ t)
    {F : Finset (Finset (Fin x.n))} (h1 : Last.Sized x.d F) (h2 : Last.Feasible r t F) (h3 : Last.Shifted F) :
    (stdGaussian (Eucl x.n)).real (gaussSet x F (errF x.n C s)) ≤ 1 / 2 + 2 * ‖tilt x C s‖ ∧
    dens x F ≤ 1 / 2 + (2 * ‖tilt x C s‖ + η) := by
  have h4 := half_tilt hr x hw hC hs hslack hrt ht h1 h2 h3 (v := 0) fun j _ => by simp
  rw [add_zero] at h4
  have h5 := (abs_le.1 (tilt_back (isClosed_gaussSet x F (errF x.n C s)) hh)).2
  have h6 : √2 * ‖tilt x C s‖ ≤ 2 * ‖tilt x C s‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (norm_nonneg _)
  have h7 := hc.family_le h1
  exact ⟨by linarith, by linarith⟩

theorem part_b (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w)
    {C s η : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hslack : r * (C * (2 * s + 1)) ≤ x.t / 8) (hrt : 4 * (r : ℝ) ≤ x.t) (hh : ‖tilt x C s‖ ≤ 1)
    {μ : Measure (Finset (Fin x.n) × Eucl x.n)} (hc : IsCoup x μ (errF x.n C s) η) (hη : 0 ≤ η)
    {Cs α ε₀ : ℝ} (hstab : ∀ A : Set (Eucl x.n), MeasurableSet A →
      (∀ y : Fin r → Eucl x.n, (∀ i, y i ∈ A) → ∑ i, y i ≠ 0) →
      ∀ e : ℝ, 0 < e → e ≤ ε₀ → 1 / 2 - e ≤ (stdGaussian (Eucl x.n)).real A →
      ∃ a : Eucl x.n, ‖a‖ = 1 ∧ (stdGaussian (Eucl x.n)).real (symmDiff A {g | 0 < ⟪a, g⟫}) ≤ Cs * e ^ α ∧
        ∀ v : Eucl x.n, (∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ A) → 0 ≤ ⟪a, v⟫)
    {K : ℕ} (hm : |(x.m K : ℝ) - x.w| ≤ r) {l ε q τ : ℝ} (hl0 : 0 ≤ l)
    (hl : lam x (x.m K) * x.z + errF x.n C s (x.m K) / (sig x * ‖prefVec x.n (x.m K)‖) ≤ l)
    (hε : 0 < ε) (hεε : ε ≤ ε₀) (hlε : l / 2 + 2 * η + 2 * ‖tilt x C s‖ ≤ ε) (hq : 0 ≤ q) (hqε : Cs * ε ^ α ≤ q ^ 2)
    (hqτ : 10 * q ≤ τ) (hτ : 0 < τ) (hτ1 : τ < 1)
    {F : Finset (Finset (Fin x.n))} (h1 : Last.Sized x.d F) (h2 : Last.Feasible r x.t F) (h3 : Last.Shifted F)
    (hF : (Last.block x.n x.d (x.m K) K).card ≤ F.card) :
    ∃ a : Fin x.n → ℝ, Monotone a ∧ ∑ i, a i = 0 ∧ ∑ i, a i ^ 2 = 1 ∧ (∀ i, |a i| ≤ τ) ∧
      dens x (symmDiff F (thr x.d a)) ≤ 3 * ε + 2 * q + r * (C * τ * (2 * s + 24 + 12 * Real.log (1 / τ))) := by
  have hp := hc.prob
  have hsg := sig_pos hr x hw
  obtain ⟨hm0, hmn, -⟩ := data_m_bounds hr x hw hwr hm
  have hv := norm_prefVec_pos hm0 hmn
  have hh0 := norm_nonneg (tilt x C s)
  have htt : (x.t : ℝ) / 2 ≤ x.t := by linarith [(Nat.cast_nonneg x.t : (0 : ℝ) ≤ x.t)]
  have hG := isClosed_gaussSet x F (errF x.n C s)
  -- lower bound for the block, hence for the family and for the shifted Gaussian set
  have hB := (block_bounds hr x hw hc hm0 hmn (a := errF x.n C s (x.m K) / (sig x * ‖prefVec x.n (x.m K)‖))
    (le_of_eq (by field_simp)) le_rfl hl).1
  have hPl : 1 / 2 - l / 2 ≤ Phi (-l) := by
    have h4 := (abs_le.1 (abs_Phi_sub_le (a := -l) (b := 0))).2
    rw [Phi_zero, zero_sub, neg_neg, abs_of_nonneg hl0] at h4
    linarith
  have hdF : dens x (Last.block x.n x.d (x.m K) K) ≤ dens x F := by unfold dens; gcongr
  have hFG := hc.family_le h1
  have hGu := (part_a hr x hw hC hs hslack hrt hh hc htt h1 h2 h3).1
  have hback := (abs_le.1 (tilt_back hG hh)).2
  have hs2 : √2 * ‖tilt x C s‖ ≤ 2 * ‖tilt x C s‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) hh0
  set A : Set (Eucl x.n) := {y | y + tilt x C s ∈ gaussSet x F (errF x.n C s)} with hA
  have hAm : MeasurableSet A := (hG.preimage (continuous_id.add continuous_const)).measurableSet
  have hno : ∀ y : Fin r → Eucl x.n, (∀ i, y i ∈ A) → ∑ i, y i ≠ 0 := fun y hy =>
    no_zero hr x hw hC hs hslack hrt htt h1 h2 h3 (v := 0) (fun j _ => by simp) y
      fun i => by rw [add_zero]; exact hy i
  have hAl : 1 / 2 - ε ≤ (stdGaussian (Eucl x.n)).real A := by linarith
  obtain ⟨a, ha, haA, hdir⟩ := hstab A hAm hno ε hε hεε hAl
  obtain ⟨hmon, hsum⟩ := dir_order x hdir
  have haq := haA.trans hqε
  have hsq : ∑ i, a i ^ 2 = 1 := by rw [← norm_sq_eucl, ha, one_pow]
  have hsmall : ∀ i, |a i| ≤ τ := fun i => by
    have hb : ∀ j : ℕ, j ≤ x.n → |⟪prefVec x.n j, basisVec x.n i⟫| ≤ 1 := fun j hj =>
      abs_inner_prefVec_basisVec_le_one hj i
    have e1 := half_tilt hr x hw hC hs hslack hrt htt h1 h2 h3 hb
    have e2 := half_tilt hr x hw hC hs hslack hrt htt h1 h2 h3 (v := -basisVec x.n i) fun j hj => by
      rw [inner_neg_right, abs_neg]; exact hb j hj
    have e3 : ∀ v : Eucl x.n, {y | y + (tilt x C s + v) ∈ gaussSet x F (errF x.n C s)} = {y | y + v ∈ A} := fun v => by
      ext y
      simp only [hA, Set.mem_ofPred_eq, add_comm (tilt x C s) v, add_assoc]
    rw [e3] at e1 e2
    have h4 := dir_small hAm ha hq (by linarith) haq (norm_basisVec i).le e1 e2
    rw [inner_basisVec] at h4
    linarith
  refine ⟨fun i => a i, hmon, hsum, hsq, hsmall, ?_⟩
  -- the three comparisons
  have t1 := hc.family_symm h1
  have t2 := dir_back hG ha hh hq haq
  rw [← hc.symm_gauss hG.measurableSet (isOpen_half a 0).measurableSet] at t2
  have hL0 : 0 ≤ Real.log (1 / τ) := Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
  set εs := C * τ * (2 * s + 24 + 12 * Real.log (1 / τ)) with hεs
  have hεs0 : 0 ≤ εs := by positivity
  have t3 := thr_close hr x hw hc ha hmon hsum hεs0
    (errF_sum_le x.n (data_n_pos x) hC hs (fun i => a i) hmon hsum hsq hτ hτ1.le hsmall)
  have t4 : εs / sig x ≤ r * εs := by
    have := mul_le_mul_of_nonneg_right (one_div_sig_le hr x hw) hεs0
    rwa [one_div_mul_eq_div] at this
  rw [← hc.symm_family h1 (thr_sized x.d fun i => a i)]
  have t5 := (measureReal_mono (μ := μ) (symmDiff_triangle {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ F}
    {ω | ω.2 ∈ gaussSet x F (errF x.n C s)} {ω | ω.1 ∈ thr x.d fun i => a i})).trans (measureReal_union_le _ _)
  have t6 := (measureReal_mono (μ := μ) (symmDiff_triangle {ω : Finset (Fin x.n) × Eucl x.n | ω.2 ∈ gaussSet x F (errF x.n C s)}
    {ω | ω.2 ∈ {g : Eucl x.n | 0 < ⟪a, g⟫}} {ω | ω.1 ∈ thr x.d fun i => a i})).trans (measureReal_union_le _ _)
  linarith

end LastClose
