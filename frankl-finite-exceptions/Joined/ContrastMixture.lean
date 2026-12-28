module

public import Joined.ContrastPositive
public import Joined.GaussianPair

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs
noncomputable section

/-- Uniform mass and pointwise bounds for the difference of the two
Gaussian tilts in §32.3. The lower bound is uniform on the bump. -/
theorem contrast_mixture_bounds (a d κ δ : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1/2) (hd : 0 < d)
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1/4) (hv : d * (v : ℝ) ≤ 1/32) :
    let H := fun t => contrastWeight a d v t - κ * contrastWeight a (4*d) v t
    Measurable H ∧
    (∀ t, contrastWeight a d v t / 2 ≤ H t ∧ 0 ≤ H t ∧ H t ≤ 2) ∧
    (∀ t, |t| ≤ δ → Real.exp (-(d * δ ^ 2)) / 2 ≤ H t) ∧
    (∫ t, H t ∂gaussianReal 0 (contrastVariance a v).toNNReal) = 1 - κ := by
  let V := contrastVariance a v
  let B (s : ℝ) := pairDenominator a s v
  let H := fun t => contrastWeight a d v t - κ * contrastWeight a (4*d) v t
  have hV : 0 ≤ V := by dsimp [V, contrastVariance]; positivity
  have h4d : 0 < 4 * d := by positivity
  have hx : 0 ≤ 1 - a ^ 2 := by nlinarith [mul_nonneg ha (show 0 ≤ 1/2-a by linarith)]
  have haV : 0 ≤ d * (v : ℝ) := by positivity
  have hB₁ : 1/2 ≤ B d := by
    dsimp [B, pairDenominator]
    nlinarith [mul_nonneg (sq_nonneg a) haV]
  have hB₄ : 1/2 ≤ B (4*d) := by
    dsimp [B, pairDenominator]
    nlinarith [mul_nonneg (sq_nonneg a) haV]
  have hBcmp : B (4*d) ≤ B d := by
    dsimp [B, pairDenominator]
    nlinarith [mul_nonneg hx haV]
  have hV₄ : 4*d*V ≤ 1/2 := by
    dsimp [V, contrastVariance]
    nlinarith [mul_nonneg haV (show 0 ≤ 1/2-a by linarith)]
  have hrad (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4*d) (hB : 1/2 ≤ B s) :
      0 ≤ s*V / B s ∧ 1 + s*V / B s ≤ 4 := by
    have hB' : 0 < B s := by linarith
    have hdv := mul_le_mul_of_nonneg_right hs' hV
    constructor
    · positivity
    · have hratio : s*V / B s ≤ 1 :=
        (div_le_iff₀ hB').mpr (by linarith)
      linarith
  have hBc (t : ℝ) :
      contrastWeight a d v t ≤ 2 ∧ 0 ≤ contrastWeight a d v t ∧
      contrastWeight a (4*d) v t ≤ 2 ∧ 0 ≤ contrastWeight a (4*d) v t := by
    have helper (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4*d) (hB : 1/2 ≤ B s) :
        contrastWeight a s v t ≤ 2 ∧ 0 ≤ contrastWeight a s v t := by
      have hp : 0 < B s := by linarith
      have hr := hrad s hs hs' hB
      have hR : Real.sqrt (1 + s*V / B s) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num; exact hr.2)
      have he : Real.exp (-(s * t ^ 2) / (2 * B s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hs (sq_nonneg t))) (by positivity)
      change Real.sqrt (1 + s*V / B s) * _ ≤ 2 ∧ 0 ≤ _
      exact ⟨by simpa using mul_le_mul hR he (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 2),
        mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le⟩
    exact ⟨(helper d hd.le (by linarith) hB₁).1, (helper d hd.le (by linarith) hB₁).2,
      (helper (4*d) h4d.le le_rfl hB₄).1, (helper (4*d) h4d.le le_rfl hB₄).2⟩
  have hBpos : 0 < B d := by linarith
  have hB4pos : 0 < B (4*d) := by linarith
  have hsqrt : 1 ≤ Real.sqrt (1 + d*V / B d) := by
    have h := (hrad d hd.le (by linarith) hB₁).1
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + d*V / B d by linarith)
  have compare (t : ℝ) : contrastWeight a (4*d) v t ≤ 2 * contrastWeight a d v t := by
    have hR : Real.sqrt (1 + (4*d)*V / B (4*d)) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num; exact (hrad (4*d) h4d.le le_rfl hB₄).2)
    have he : Real.exp (-((4*d) * t^2) / (2 * B (4*d))) ≤
        Real.exp (-(d * t^2) / (2 * B d)) := by
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact (div_le_div_of_nonneg_left (by positivity)
        (show 0 < 2 * B (4*d) by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hd.le (sq_nonneg t)]) (by positivity))
    change Real.sqrt (1 + (4*d)*V / B (4*d)) * _ ≤
      2 * (Real.sqrt (1 + d*V / B d) * Real.exp (-(d*t^2)/(2*B d)))
    calc
      _ ≤ 2 * Real.exp (-(d*t^2)/(2*B d)) :=
        mul_le_mul hR he (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_mul_of_one_le_left (Real.exp_pos _).le hsqrt
  have hpoint (t : ℝ) : contrastWeight a d v t / 2 ≤ H t ∧ 0 ≤ H t ∧ H t ≤ 2 := by
    obtain ⟨hu,hp,_,hp'⟩ := hBc t
    have hs := mul_le_mul_of_nonneg_left (compare t) hκ
    have hk := mul_le_mul_of_nonneg_right hκ₁ hp
    dsimp [H]
    constructor
    · nlinarith only [hs, hk]
    · constructor <;> nlinarith only [hs, hk, hu, hp, mul_nonneg hκ hp']
  have hmeas (s : ℝ) : Measurable (contrastWeight a s v) := by
    unfold contrastWeight
    fun_prop
  change Measurable H ∧ _ ∧ _ ∧ _
  refine ⟨(hmeas d).sub ((hmeas (4*d)).const_mul κ), hpoint, ?_, ?_⟩
  · intro t ht
    have hδ : 0 ≤ δ := (abs_nonneg t).trans ht
    have hsq : t ^ 2 ≤ δ ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht (2 : ℕ)
    have he : Real.exp (-(d*δ^2)) ≤ Real.exp (-(d*t^2)/(2*B d)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity : 0 < 2*B d)]
      have hx := mul_le_mul_of_nonneg_left hsq hd.le
      have hy := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * B d by linarith) (mul_nonneg hd.le (sq_nonneg δ))
      nlinarith only [hx, hy]
    have hbase : Real.exp (-(d*δ^2)) ≤ contrastWeight a d v t :=
      he.trans (le_mul_of_one_le_left (Real.exp_pos _).le hsqrt)
    exact (div_le_div_of_nonneg_right hbase (by norm_num)).trans (hpoint t).1
  · let μ := gaussianReal 0 V.toNNReal
    have hi (s : ℝ) (hs : ∀ t, 0 ≤ contrastWeight a s v t ∧ contrastWeight a s v t ≤ 2) :
        Integrable (contrastWeight a s v) μ := (integrable_const (2 : ℝ)).mono'
      (hmeas s).aestronglyMeasurable (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hs t).1]; exact (hs t).2)
    have hdint := hi d (fun t => ⟨(hBc t).2.1, (hBc t).1⟩)
    have h4int := hi (4*d) (fun t => ⟨(hBc t).2.2.2, (hBc t).2.2.1⟩)
    change (∫ t, contrastWeight a d v t - κ * contrastWeight a (4*d) v t ∂μ) = _
    rw [integral_sub hdint (h4int.const_mul κ), integral_const_mul,
      (gaussian_pair_marginals a d v ha ha₁ hd hBpos).1,
      (gaussian_pair_marginals a (4*d) v ha ha₁ h4d hB4pos).1, mul_one]

end
end Window.Pairs
