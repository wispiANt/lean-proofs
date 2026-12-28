module

public import FixedProof.LinearJets

@[expose] public section

open Filter Set
open scoped ContDiff

namespace Nonlinear

variable {r : ℕ}

private theorem cutoff_hasDeriv (i j k : Fin r) (M : (Fin r → ℝ) → ℝ)
    (C₀ β a κ Q z : ℝ) (x : Fin r → ℝ) :
    let M' := fun v : Fin r → ℝ => M v * slope C₀ (v i)
    let s := Real.smoothTransition ((4 - (β * (z - x j)) ^ 2) / 3)
    HasDerivAt (fun u => cutoffWeight i j k M C₀ β a κ Q u x)
      (cutoffWeight i j k M' C₀ β a κ Q z x * s * β) z := by
  intro M' s
  have hlin : HasDerivAt (fun u : ℝ => β * (u - x j)) β z := by
    simpa only [id, mul_one] using ((hasDerivAt_id z).sub_const (x j)).const_mul β
  have hs : HasDerivAt (fun u : ℝ => saturation (β * (u - x j))) (s * β) z := by
    have h := (saturation_derivative (β * (z - x j))).comp z hlin
    exact h
  have he := (hs.const_mul (slope C₀ (x i))).exp
  have H := he.const_mul (matchedWeight k a κ Q x * M x)
  convert H using 1 <;> simp only [cutoffWeight, M'] <;> try ring

/-- The differentiated cutoff weights give a common Lipschitz bound in the
spatial scores and the scalar cutoff. -/
theorem cutoffWeight_lipschitz (hr : 2 ≤ r) (i j : Fin r)
    {aMin aMax B C₀ : ℝ} {M : (Fin r → ℝ) → ℝ}
    (hM : Function.HasTemperateGrowth M) (hmin : 0 < aMin) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r, ∀ β : ℝ, |β| ≤ B →
      ∀ z v : ℝ, ∀ x y : Fin r → ℝ,
        |cutoffWeight i j k M C₀ β a κ Q z x - cutoffWeight i j k M C₀ β a κ Q v y| ≤
          C * (‖x - y‖ + |z - v|) := by
  let M' := fun v : Fin r → ℝ => M v * slope C₀ (v i)
  have hM' : Function.HasTemperateGrowth M' := hM.mul ((slope_growth C₀).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).hasTemperateGrowth)
  obtain ⟨Hx, Hx0, hHx⟩ := normalized_cutoff_jets (B := B) (aMax := aMax) hr i j 1 hM hmin hC₀
  obtain ⟨Hz, Hz0, hHz⟩ := normalized_cutoff_jets (B := B) (aMax := aMax) hr i j 0 hM' hmin hC₀
  let C := Hx + Hz * B
  have C0 : 0 < C := add_pos_of_pos_of_nonneg Hx0 (mul_nonneg Hz0.le hB)
  refine ⟨C, C0, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k β hβ z v x y
  let G := cutoffWeight i j k M C₀ β a κ Q
  have exp_le (w : Fin r → ℝ) : Real.exp (-(aMin / 4) * ‖w‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have smooth (t : ℝ) : ContDiff ℝ ∞ (G t) := by
    have hj : ContDiff ℝ ∞ (fun w : Fin r → ℝ => w j) := contDiff_apply ℝ _ j
    have hi : ContDiff ℝ ∞ (fun w : Fin r → ℝ => w i) := contDiff_apply ℝ _ i
    have hs := smooth_saturation.comp (contDiff_const.mul (contDiff_const.sub hj) :
      ContDiff ℝ ∞ (fun w : Fin r → ℝ => β * (t - w j)))
    exact (((smooth_matched k a κ Q).mul hM.1).mul
      (((smooth_slope C₀).comp hi).mul hs).exp)
  have hfd (w : Fin r → ℝ) : ‖fderiv ℝ (G z) w‖ ≤ Hx := by
    rw [← norm_iteratedFDeriv_one]
    exact (hHx ha ha' hκ hκ' hQ hq k β hβ z 1 le_rfl w).trans
      (mul_le_of_le_one_right Hx0.le (exp_le w))
  have hderiv (t : ℝ) : ‖deriv (fun t => G t y) t‖ ≤ Hz * B := by
    rw [Real.norm_eq_abs, (cutoff_hasDeriv i j k M C₀ β a κ Q t y).deriv]
    simp only [abs_mul]
    have wBound : |cutoffWeight i j k M' C₀ β a κ Q t y| ≤ Hz := by
      have h := (hHz ha ha' hκ hκ' hQ hq k β hβ t 0 le_rfl y).trans
        (mul_le_of_le_one_right Hz0.le (exp_le y))
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
    have speed : |Real.smoothTransition ((4 - (β * (t - y j)) ^ 2) / 3)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) speed |>.trans wBound)
      hβ (abs_nonneg _) Hz0.le
  have h1 := (convex_univ : Convex ℝ (univ : Set (Fin r → ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (smooth z).differentiable (by simp) w) (fun w _ => hfd w) (mem_univ y) (mem_univ x)
  have h2 := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun t => G t y) (fun t _ => (cutoff_hasDeriv i j k M C₀ β a κ Q t y).differentiableAt)
    (fun t _ => hderiv t) (mem_univ v) (mem_univ z)
  change |G z x - G v y| ≤ _
  calc
    _ ≤ |G z x - G z y| + |G z y - G v y| := by
      have h := abs_add_le (G z x - G z y) (G z y - G v y)
      rwa [sub_add_sub_cancel] at h
    _ ≤ Hx * ‖x - y‖ + (Hz * B) * |z - v| := by
      exact add_le_add (by simpa only [Real.norm_eq_abs] using h1)
        (by simpa only [Real.norm_eq_abs] using h2)
    _ ≤ C * (‖x - y‖ + |z - v|) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg Hz0.le hB)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left Hx0.le) (abs_nonneg _))

end Nonlinear
