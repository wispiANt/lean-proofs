module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic
public import Joined.ContrastGaussianDerivatives
public import Joined.ContrastMixture

@[expose] public section

open scoped NNReal

namespace Window.Pairs
noncomputable section

/-- The actual Gaussian mixture of §32.3 has a derivative envelope
uniform in the variance and the correlation parameter, with a fixed
quadratic decay rate. -/
theorem contrast_mixture_jet_bound (a d κ : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1/2) (hd : 0 < d)
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1/4) (hv : d*(v : ℝ) ≤ 1/32)
    (n : ℕ) (t : ℝ) :
    let H := fun t => contrastWeight a d v t - κ * contrastWeight a (4*d) v t
    ‖iteratedFDeriv ℝ n H t‖ ≤
      3 * n.factorial * Real.exp (-(d/5)*t^2) * (1+8*d*(1+|t|))^n := by
  intro H
  let V := contrastVariance a v
  let B (s : ℝ) := pairDenominator a s v
  let u (s : ℝ) := s/(2*B s)
  let N (s : ℝ) := Real.sqrt (1+s*V/B s)
  have hx : 0 ≤ 1-a^2 := by nlinarith [mul_nonneg ha (show 0 ≤ 1/2-a by linarith)]
  have hV : 0 ≤ V := by dsimp [V, contrastVariance]; positivity
  have hB (s : ℝ) (hs : d ≤ s) (hs' : s ≤ 4*d) : 1/2 ≤ B s ∧ B s ≤ 5/2 := by
    have hs₀ : 0 ≤ s := hd.le.trans hs
    have hm := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (v : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_left (show s*(v : ℝ) ≤ 1/8 by linarith) hx
    dsimp [B, pairDenominator]
    constructor
    · nlinarith only [hb, sq_nonneg a, ha]
    · nlinarith only [ha₁, mul_nonneg ha (show 0 ≤ 1/2-a by linarith),
        mul_nonneg hx (mul_nonneg hs₀ (show 0 ≤ (v : ℝ) by positivity))]
  have hV₄ : 4*d*V ≤ 1/2 := by
    dsimp [V, contrastVariance]
    nlinarith [mul_nonneg (show 0 ≤ d*(v : ℝ) by positivity) (show 0 ≤ 1/2-a by linarith)]
  let E := (n.factorial : ℝ) * Real.exp (-(d/5)*t^2) * (1+8*d*(1+|t|))^n
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEq (s : ℝ) : contrastWeight a s v =
      fun x => N s * Real.exp (-(u s*x^2)) := by
    funext x
    unfold contrastWeight N V u B
    congr 2
    ring
  have hdiff (s : ℝ) : ContDiff ℝ ⊤ (contrastWeight a s v) := by
    rw [hEq]
    fun_prop
  have hh (s : ℝ) (hs : d ≤ s) (hs' : s ≤ 4*d) :
      |iteratedDeriv n (contrastWeight a s v) t| ≤ 2*E := by
    obtain ⟨hb₁,hb₂⟩ := hB s hs hs'
    have hb : 0 < B s := by linarith
    have hlow : d/5 ≤ u s := by
      apply (le_div_iff₀ (show 0 < 2*B s by positivity)).mpr
      nlinarith only [hs, mul_le_mul_of_nonneg_left hb₂ hd.le]
    have hhigh : u s ≤ 4*d := by
      apply (div_le_iff₀ (show 0 < 2*B s by positivity)).mpr
      nlinarith only [hs', mul_le_mul_of_nonneg_left hb₁ hd.le]
    have hn : N s ≤ 2 := by
      have hq : s*V/B s ≤ 1 := (div_le_iff₀ hb).mpr (by linarith [mul_le_mul_of_nonneg_right hs' hV])
      rw [show N s = Real.sqrt (1+s*V/B s) by rfl, ← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hg := gaussian_factor_derivative_bound (d/5) (4*d) (u s) (by positivity) hlow hhigh n t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hg
    have hg' : |iteratedDeriv n (fun x => Real.exp (-(u s*x^2))) t| ≤ E := by
      convert hg using 1 <;> dsimp only [E] <;> ring_nf
    rw [hEq, iteratedDeriv_const_mul _ (show ContDiffAt ℝ n (fun x => Real.exp (-(u s*x^2))) t by
      fun_prop), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hn hg' (abs_nonneg _) (by norm_num)
  have hds : d ≤ 4*d := by linarith
  have hC : ContDiff ℝ ⊤ (fun x => κ * contrastWeight a (4*d) v x) := contDiff_const.mul (hdiff _)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  change |iteratedDeriv n (contrastWeight a d v - fun x => κ * contrastWeight a (4*d) v x) t| ≤ _
  rw [iteratedDeriv_sub ((hdiff d).of_le (by simp)).contDiffAt (hC.of_le (by simp)).contDiffAt]
  rw [iteratedDeriv_const_mul _ ((hdiff (4*d)).of_le (by simp)).contDiffAt]
  calc
    _ ≤ |iteratedDeriv n (contrastWeight a d v) t| +
        |κ * iteratedDeriv n (contrastWeight a (4*d) v) t| := abs_sub _ _
    _ ≤ 2*E + κ*(2*E) := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add (hh d le_rfl hds) (mul_le_mul_of_nonneg_left (hh (4*d) hds le_rfl) hκ)
    _ ≤ 3*E := by nlinarith only [mul_le_mul_of_nonneg_right hκ₁ hE,hE]
    _ = _ := by dsimp [E]; ring

end
end Window.Pairs
