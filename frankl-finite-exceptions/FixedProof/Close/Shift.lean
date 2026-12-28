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
public import FixedProof.Close.Prob
public import FixedProof.Close.Tilt
public import FixedProof.Close.Expand
public import Joined.G4Half.Half

@[expose] public section

/-!
# Theorem 16: the tilt, and the half bound for the shifted Gaussian set
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LastClose

open HalfBound (Phi half_bound)

variable {r : ℕ}

/-- the error `e_j` of (5.1) with `x = s` -/
noncomputable def errF (n : ℕ) (C s : ℝ) (j : ℕ) : ℝ := C * (s + Real.log (2 + min (j : ℝ) ((n : ℝ) - j)))

/-- the tilt `h` -/
noncomputable def tilt (x : Last.Data r) (C s : ℝ) : Eucl x.n := tiltVec x.n (C / sig x) (rexp s)

lemma one_div_sig_le (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) : 1 / sig x ≤ r := by
  have hs := sig_pos hr x hw
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 / (r : ℝ) ≤ √(1 / (2 * (r : ℝ))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [div_le_iff₀ hs]
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (sig_ge hr x hw)) (by linarith : (0 : ℝ) ≤ r)
  rwa [mul_one_div_cancel (by linarith)] at h2

lemma norm_tilt_le (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) :
    ‖tilt x C s‖ ≤ 3 * r * C * rexp (-(s / 2)) := by
  have hsg := sig_pos hr x hw
  have h1 := norm_sq_tiltVec_le (n := x.n) (C1 := C / sig x) (D := rexp s) (by positivity) (Real.one_le_exp hs)
  have h2 : C / sig x ≤ r * C := by
    have := mul_le_mul_of_nonneg_right (one_div_sig_le hr x hw) hC.le
    rwa [one_div_mul_eq_div] at this
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h1.trans ?_
  have h3 : (C / sig x) ^ 2 ≤ (r * C) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (3 * r * C * rexp (-(s / 2))) ^ 2 = 9 * (r * C) ^ 2 / rexp s := by
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(s / 2) = -s by push_cast; ring, Real.exp_neg]; ring
  rw [h4]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (r * C)]) (Real.exp_pos _).le

lemma errF_le (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) {j : ℕ}
    (hj : j ≤ x.n) : errF x.n C s j ≤ sig x * ⟪prefVec x.n j, tilt x C s⟫ + C * (2 * s + 1) := by
  have hsg := sig_pos hr x hw
  rw [tilt, inner_prefVec_tiltVec _ _ _ hj, potF, errF]
  set a := min (j : ℝ) ((x.n : ℝ) - j) with ha
  have hjr : (j : ℝ) ≤ x.n := by exact_mod_cast hj
  have ha0 : 0 ≤ a := le_min (Nat.cast_nonneg _) (by linarith)
  have hD := Real.one_le_exp hs
  have h1 : Real.log (2 + a) ≤ 1 + s + Real.log (1 + a / rexp s) := by
    have h2 : 2 + a ≤ 2 * rexp s * (1 + a / rexp s) := by
      have : 2 * rexp s * (1 + a / rexp s) = 2 * rexp s + 2 * a := by field_simp
      linarith
    refine (Real.log_le_log (by linarith) h2).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : sig x * (C / sig x * Real.log (1 + a / rexp s)) = C * Real.log (1 + a / rexp s) := by field_simp
  rw [h3]
  have := mul_le_mul_of_nonneg_left h1 hC.le
  linarith

/-- no `r` points of the shifted Gaussian set, or of a small translate, have sum zero -/
lemma no_zero (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hslack : r * (C * (2 * s + 1)) ≤ x.t / 8) (hrt : 4 * (r : ℝ) ≤ x.t) {t : ℕ} (ht : (x.t : ℝ) / 2 ≤ t)
    {F : Finset (Finset (Fin x.n))} (h1 : Last.Sized x.d F) (h2 : Last.Feasible r t F) (h3 : Last.Shifted F)
    {v : Eucl x.n} (hv : ∀ j : ℕ, j ≤ x.n → |⟪prefVec x.n j, v⟫| ≤ 1) (y : Fin r → Eucl x.n)
    (hy : ∀ i, y i + (tilt x C s + v) ∈ gaussSet x F (errF x.n C s)) : ∑ i, y i ≠ 0 := by
  intro h0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  have htn : t ≤ x.n := by
    obtain ⟨X, hX, -⟩ := Set.mem_iUnion₂.1 (hy ⟨0, by omega⟩)
    have := h2 (fun _ => X) fun _ => hX
    omega
  obtain ⟨j, hj1, hjn, hcut⟩ := cut_gauss x ht1 htn h1 h2 h3 hy
  have h4 : ∑ i, ⟪prefVec x.n j, y i + (tilt x C s + v)⟫ =
      r * (⟪prefVec x.n j, tilt x C s⟫ + ⟪prefVec x.n j, v⟫) := by
    simp_rw [inner_add_right, sum_add_distrib]
    rw [← inner_sum, h0, inner_zero_right, zero_add, sum_const, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [h4] at hcut
  have h5 := mul_le_mul_of_nonneg_left (errF_le hr x hw hC hs hjn.le) hr0.le
  have h6 : -(1 / 2 : ℝ) ≤ sig x * ⟪prefVec x.n j, v⟫ := by
    have := (abs_le.1 (hv j hjn.le)).1
    have h7 := mul_le_mul_of_nonneg_left this (sig_pos hr x hw).le
    linarith [sig_le_half x]
  have h7 := mul_le_mul_of_nonneg_left h6 hr0.le
  have h8 : (0 : ℝ) ≤ x.u * j / x.n := by positivity
  linarith

/-- `E(F, e) - h` and its translates by small `v` have measure at most `1/2` -/
lemma half_tilt (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hslack : r * (C * (2 * s + 1)) ≤ x.t / 8) (hrt : 4 * (r : ℝ) ≤ x.t) {t : ℕ} (ht : (x.t : ℝ) / 2 ≤ t)
    {F : Finset (Finset (Fin x.n))} (h1 : Last.Sized x.d F) (h2 : Last.Feasible r t F) (h3 : Last.Shifted F)
    {v : Eucl x.n} (hv : ∀ j : ℕ, j ≤ x.n → |⟪prefVec x.n j, v⟫| ≤ 1) :
    (stdGaussian (Eucl x.n)).real {y | y + (tilt x C s + v) ∈ gaussSet x F (errF x.n C s)} ≤ 1 / 2 :=
  half_bound (by omega : 2 ≤ r)
    ((isClosed_gaussSet x F _).preimage (continuous_id.add continuous_const)).measurableSet
    fun y hy => no_zero hr x hw hC hs hslack hrt ht h1 h2 h3 hv y hy

/-- translation back by the tilt -/
lemma tilt_back {n : ℕ} {G : Set (Eucl n)} (hG : IsClosed G) {h : Eucl n} (hh : ‖h‖ ≤ 1) :
    |(stdGaussian (Eucl n)).real G - (stdGaussian (Eucl n)).real {y | y + h ∈ G}| ≤ √2 * ‖h‖ := by
  have h1 := stdGaussian_real_add_sub_le (hG.preimage (continuous_id.add continuous_const)).measurableSet hh
    (A := {y | y + h ∈ G})
  have h2 : (fun y => y + h) '' {y | y + h ∈ G} = G := by
    ext g; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · exact fun hg => ⟨g - h, by simpa using hg, by simp⟩
  rwa [h2] at h1

end LastClose
