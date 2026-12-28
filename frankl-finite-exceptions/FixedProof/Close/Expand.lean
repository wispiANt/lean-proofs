module

public import Joined.G4Half.Ball
public import Joined.G4Half.Calculus
public import Joined.G4Half.Contact
public import Joined.G4Half.ContactAux
public import Joined.G4Half.HeatCont
public import Joined.G4Half.Normal
public import Joined.G4Half.Score
public import Joined.G4Half.Sets
public import Joined.PriceNoiseDensity
public import Joined.PriceNoiseHeat
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import FixedProof.Close.CommonCut
public import FixedProof.Close.Lemma14
public import Joined.G4Half.Half

@[expose] public section

/-!
# Step (3) of Theorem 15: the enlarged Gaussian set
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Pointwise

namespace LastClose

open HalfBound (Phi half_bound_dist)

variable {r : ℕ}

/-- `{g ⊥ u : |g| ≤ ρ}` -/
def disc {n : ℕ} (u : Eucl n) (ρ : ℝ) : Set (Eucl n) := {g | ⟪u, g⟫ = 0 ∧ ‖g‖ ≤ ρ}

lemma isCompact_disc {n : ℕ} (u : Eucl n) (ρ : ℝ) : IsCompact (disc u ρ) := by
  have h1 : IsClosed {g : Eucl n | ⟪u, g⟫ = 0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have h2 : IsClosed {g : Eucl n | ‖g‖ ≤ ρ} := isClosed_le continuous_norm continuous_const
  have hcl : IsClosed (disc u ρ) := h1.inter h2
  exact (isCompact_closedBall (0 : Eucl n) ρ).of_isClosed_subset hcl fun g hg => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hg.2

lemma isClosed_enlarged (x : Last.Data r) (F : Finset (Finset (Fin x.n))) (e : ℕ → ℝ) (u : Eucl x.n) (ρ : ℝ) :
    IsClosed (gaussSet x F e + disc u ρ) := (isClosed_gaussSet x F e).add_right_of_isCompact (isCompact_disc u ρ)

lemma cut_real (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {j : ℕ} (h0 : 0 < j) (hn : j < x.n) :
    (x.t : ℝ) + x.u * j / x.n = r * (lam x j * x.z) * (sig x * ‖prefVec x.n j‖) := by
  have hs := sig_pos hr x hw
  have hv := norm_prefVec_pos h0 hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [← zCut_eq_lam_mul_z hr x hw]; unfold zCut; field_simp

/-- (6.2): points of the Gaussian set have a common cut with a small sum -/
lemma cut_gauss (x : Last.Data r) {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ x.n) {F : Finset (Finset (Fin x.n))} {e : ℕ → ℝ}
    (h1 : Last.Sized x.d F) (h2 : Last.Feasible r t F) (h3 : Last.Shifted F) {g : Fin r → Eucl x.n}
    (hg : ∀ i, g i ∈ gaussSet x F e) : ∃ j : ℕ, 1 ≤ j ∧ j < x.n ∧
      sig x * ∑ i, ⟪prefVec x.n j, g i⟫ ≤ -((t : ℝ) + x.u * j / x.n) + r * e j := by
  have hX : ∀ i, ∃ X ∈ F, ∀ j : ℕ, 1 ≤ j → j < x.n →
      x.p * j + sig x * ⟪prefVec x.n j, g i⟫ ≤ ((X ∩ Last.inside x.n j).card : ℝ) + e j :=
    fun i => by simpa [gaussSet] using hg i
  choose X hX hXg using hX
  obtain ⟨j, hj1, hjn, hcut⟩ := common_cut h1 h3 h2 ht htn x.hd X hX
  refine ⟨j, hj1, hjn, ?_⟩
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => hXg i j hj1 hjn
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : ∑ i : Fin r, ((X i ∩ Last.inside x.n j).card : ℝ) + t ≤ j := by exact_mod_cast hcut
  have hu := data_u_real x
  have hn0 : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have h6 : (r : ℝ) * (x.p * j) = j + x.u * j / x.n := by
    unfold Last.Data.p; field_simp; linear_combination (-(1 : ℝ)) * hu
  linarith

/-- **Step (3).** -/
theorem expand (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) {m : ℕ}
    (hm : |(m : ℝ) - x.w| ≤ r) {e : ℕ → ℝ} {a κ δ : ℝ} (hκ : κ < 1)
    (he : ∀ j : ℕ, 1 ≤ j → j < x.n → e j ≤ a * (lam x j * x.z) * (sig x * ‖prefVec x.n j‖))
    (hs : ∀ s : ℝ, 0 ≤ s → 1 - κ ≤ (1 - a) * (1 + s) -
      2 * √(r : ℝ) * (s ^ (1 / 4 : ℝ) + x.w ^ (-(1 / 2 : ℝ))) * δ)
    {F : Finset (Finset (Fin x.n))} (h1 : Last.Sized x.d F) (h2 : Last.Feasible r x.t F) (h3 : Last.Shifted F) :
    (stdGaussian (Eucl x.n)).real (gaussSet x F e + disc (unitPref x.n m) (δ * x.z)) ≤ Phi (-(x.z * (1 - κ))) := by
  have hz := data_z_pos hr x hw
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hw0 := data_w_pos x
  set E' := gaussSet x F e + disc (unitPref x.n m) (δ * x.z) with hE'
  have hcl : IsClosed E' := isClosed_enlarged x F e _ _
  rcases E'.eq_empty_or_nonempty with hem | hne
  · rw [hem, measureReal_empty]; exact (HalfBound.Phi_pos _).le
  refine half_bound_dist (by omega : 2 ≤ r) hcl (mul_pos hz (by linarith)) fun y hy => ?_
  choose p hp hd using fun i => hcl.exists_infDist_eq_dist hne (y i)
  simp_rw [hd]
  choose g hg f hf hgf using fun i => Set.mem_add.1 (hp i)
  obtain ⟨j, hj1, hjn, hcut⟩ := cut_gauss x x.ht (by have := x.htd; omega) h1 h2 h3 hg
  have hsg := sig_pos hr x hw
  have hv := norm_prefVec_pos hj1 hjn
  have hN : 0 < sig x * ‖prefVec x.n j‖ := by positivity
  rw [cut_real hr x hw hj1 hjn] at hcut
  have hu : ∀ v : Eucl x.n, ⟪prefVec x.n j, v⟫ = ‖prefVec x.n j‖ * ⟪unitPref x.n j, v⟫ := fun v => by
    rw [unitPref, real_inner_smul_left]; field_simp
  simp_rw [hu, ← mul_sum] at hcut
  have hg1 : ∑ i, ⟪unitPref x.n j, g i⟫ ≤ -(r * (lam x j * x.z) * (1 - a)) := by
    refine le_of_mul_le_mul_right ?_ hN
    have := mul_le_mul_of_nonneg_left (he j hj1 hjn) hr0.le
    linarith
  have hs0 : 0 ≤ lam x j - 1 := by linarith [lam_ge_one hr x hw hj1 hjn]
  have hproj := proj_unitPref_le hr x hw hwr hm hj1 hjn
  have hf1 : ∀ i, ⟪unitPref x.n j, f i⟫ ≤
      2 * √(r : ℝ) * ((lam x j - 1) ^ (1 / 4 : ℝ) + x.w ^ (-(1 / 2 : ℝ))) * (δ * x.z) := fun i => by
    have h4 : ⟪unitPref x.n j, f i⟫ =
        ⟪unitPref x.n j - ⟪unitPref x.n j, unitPref x.n m⟫ • unitPref x.n m, f i⟫ := by
      rw [inner_sub_left, real_inner_smul_left, (hf i).1, mul_zero, sub_zero]
    rw [h4]
    exact (real_inner_le_norm _ _).trans (mul_le_mul hproj (hf i).2 (norm_nonneg _) (by positivity))
  have hf2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => hf1 i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hf2
  have h5 : -(∑ i, ⟪unitPref x.n j, g i⟫) - ∑ i, ⟪unitPref x.n j, f i⟫ ≤ ∑ i, dist (y i) (p i) := by
    have h0 : ∑ i, ⟪unitPref x.n j, y i⟫ = 0 := by rw [← inner_sum, hy, inner_zero_right]
    have h6 : ∑ i, ⟪unitPref x.n j, y i - p i⟫ ≤ ∑ i, dist (y i) (p i) := sum_le_sum fun i _ => by
      have := real_inner_le_norm (unitPref x.n j) (y i - p i)
      rwa [norm_unitPref hj1 hjn, one_mul, ← dist_eq_norm] at this
    simp_rw [← hgf, inner_sub_right, inner_add_right, sum_sub_distrib, sum_add_distrib, h0] at h6
    simp_rw [← hgf]
    linarith
  refine le_trans ?_ h5
  have h6 := mul_le_mul_of_nonneg_left (hs _ hs0) (mul_pos hr0 hz).le
  linarith

end LastClose
