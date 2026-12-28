module

public import FixedProof.CutoffLipschitz
public import FixedProof.CutoffZero

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace Nonlinear
noncomputable section

variable {r : ℕ}

def penaltyKernel (C₀ δ α' α : ℝ) (W : (Fin r → ℝ) → ℝ)
    (i j : Fin r) (z : ℝ) (x : Fin r → ℝ) : ℝ :=
  nonlinearSystem C₀ δ α' α W i j z x - z * rowWeight δ α' α W i x

private theorem kernel_formula (hr : 2 ≤ r) (i j k : Fin r)
    (C₀ δ α' α a κ Q z : ℝ) (x : Fin r → ℝ) :
    let β : ℝ := if j = i then 1 else -((r : ℝ) - 1)
    let G := cutoffWeight i j k (mask δ α' α i) C₀ β a κ Q
    let e := z - x j
    penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) i j z x =
      e * ∫ t in (0 : ℝ)..1, G (x j + t * e) x - G (x j) x := by
  intro β G e
  let R := rowWeight δ α' α (matchedWeight k a κ Q) i x
  let F := fun u => nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j u x
  let L := fun t : ℝ => x j + t * e
  have Gx : G (x j) x = R := by
    simp [G, R, cutoffWeight, rowWeight, saturation_local (t := 0) (by norm_num)]
  have hD (t : ℝ) : HasDerivAt (fun t => F (L t) - L t * R)
      ((G (L t) x - G (x j) x) * e) t := by
    have hlin : HasDerivAt L e t := by
      simpa only [L, id, one_mul] using ((hasDerivAt_id t).mul_const e).const_add (x j)
    have hF : HasDerivAt F (G (L t) x) (L t) := by
      have h := system_cutoff_derivative hr C₀ δ α' α (matchedWeight k a κ Q) i j x (L t)
      by_cases hji : j = i <;>
        simpa only [F, G, rowWeight, cutoffWeight, penaltyArgument, β, hji, ite_true, ite_false, one_mul] using h
    have h := (hF.comp t hlin).sub (hlin.mul_const R)
    have eq : (G (L t) x - R) * e = G (L t) x * e - e * R := by ring
    rw [Gx, eq]
    exact h
  have hg : Continuous (fun t : ℝ => G (L t) x) := by
    have hs := smooth_saturation.continuous.comp (show Continuous (fun t : ℝ => β * (L t - x j)) by
      unfold L
      fun_prop)
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hs))
  have hc : Continuous (fun t => (G (L t) x - G (x j) x) * e) :=
    (hg.sub continuous_const).mul continuous_const
  have hz : F (x j) = x j * R := by
    unfold F R nonlinearSystem
    split <;> simp [penalty, mul_comm]
  have he : L 1 = z := by unfold L e; ring
  have h₀ : L 0 = x j := by simp [L]
  have H := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hD t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const, he, h₀, hz, sub_self, sub_zero] at H
  simpa only [penaltyKernel, F, R, L, mul_comm e] using H.symm

private theorem abs_interval_le {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |F t| ≤ C) : |∫ t in (0 : ℝ)..1, F t| ≤ C := by
  have hh : (∫ t in (0 : ℝ)..1, |F t|) ≤ ∫ t in (0 : ℝ)..1, C := by
    exact integral_mono_on (by norm_num) (hF.abs.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) h
  have hab := intervalIntegral.norm_integral_le_integral_norm (f := F) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
  simpa [Real.norm_eq_abs] using hab.trans hh

/-- Comparison at two deterministic fills over the same Gaussian contrast.
The residual supplies a factor in the score variation even when it is large. -/
theorem penaltyKernel_variation (hr : 2 ≤ r) (i j : Fin r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r, ∀ z : ℝ,
      ∀ x y : Fin r → ℝ, ‖x - y‖ ≤ |x j - y j| →
      |penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) i j z x -
        penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) i j z y| ≤
        C * |x j - y j| * (|z - y j| + |x j - y j|) := by
  let β : ℝ := if j = i then 1 else -((r : ℝ) - 1)
  let M := mask δ α' α i
  obtain ⟨C, C0, hC⟩ := cutoffWeight_lipschitz (B := |β|) (aMax := aMax) hr i j
    (mask_growth hδ α' α i) hmin (abs_nonneg β) hC₀
  refine ⟨6 * C, by positivity, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k z x y hxy
  let G := cutoffWeight i j k M C₀ β a κ Q
  let e := fun w : Fin r → ℝ => z - w j
  let L := fun (w : Fin r → ℝ) (t : ℝ) => w j + t * e w
  let B := fun (w : Fin r → ℝ) (t : ℝ) => G (L w t) w - G (w j) w
  let A := fun w : Fin r → ℝ => ∫ t in (0 : ℝ)..1, B w t
  have hcont (w : Fin r → ℝ) : Continuous (B w) := by
    have s := smooth_saturation.continuous.comp (show Continuous (fun t : ℝ => β * (L w t - w j)) by
      unfold L
      fun_prop)
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul s))).sub continuous_const
  have Ldiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |L x t - L y t| ≤ |x j - y j| := by
    have eq : L x t - L y t = (1 - t) * (x j - y j) := by unfold L e; ring
    rw [eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
  have Ax : |A x| ≤ C * |e x| := by
    apply abs_interval_le (hcont x)
    intro t ht
    have h := hC ha ha' hκ hκ' hQ hq k β le_rfl (L x t) (x j) x x
    have heq : L x t - x j = t * e x := by unfold L; ring
    rw [sub_self, norm_zero, zero_add, heq, abs_mul, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) C0.le)
  have AB : |A x - A y| ≤ (4 * C) * |x j - y j| := by
    unfold A
    rw [← intervalIntegral.integral_sub ((hcont x).intervalIntegrable 0 1) ((hcont y).intervalIntegrable 0 1)]
    apply abs_interval_le ((hcont x).sub (hcont y))
    intro t ht
    change |B x t - B y t| ≤ _
    have eq : B x t - B y t = (G (L x t) x - G (L y t) y) - (G (x j) x - G (y j) y) := by
      unfold B
      ring
    rw [eq]
    apply (abs_sub _ _).trans
    have h1 := hC ha ha' hκ hκ' hQ hq k β le_rfl (L x t) (L y t) x y
    have h2 := hC ha ha' hκ hκ' hQ hq k β le_rfl (x j) (y j) x y
    have hi := add_le_add
      (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hxy (Ldiff t ht)) C0.le))
      (h2.trans (mul_le_mul_of_nonneg_left (add_le_add hxy le_rfl) C0.le))
    exact hi.trans_eq (by ring)
  have hx : penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) i j z x = e x * A x :=
    kernel_formula hr i j k C₀ δ α' α a κ Q z x
  have hy : penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) i j z y = e y * A y :=
    kernel_formula hr i j k C₀ δ α' α a κ Q z y
  rw [hx, hy]
  have heq : e x * A x - e y * A y = (e x - e y) * A x + e y * (A x - A y) := by ring
  have hd : |e x - e y| = |x j - y j| := by
    have e' : e x - e y = -(x j - y j) := by unfold e; ring
    rw [e', abs_neg]
  have he : |e x| ≤ |e y| + |x j - y j| := by
    have h := abs_add_le (e y) (e x - e y)
    rwa [hd, show e y + (e x - e y) = e x by ring] at h
  rw [heq]
  calc
    _ ≤ |e x - e y| * |A x| + |e y| * |A x - A y| := by
      simpa only [abs_mul] using abs_add_le ((e x - e y) * A x) (e y * (A x - A y))
    _ ≤ |x j - y j| * (C * (|e y| + |x j - y j|)) + |e y| * ((4 * C) * |x j - y j|) := by
      rw [hd]
      exact add_le_add (mul_le_mul_of_nonneg_left (Ax.trans (mul_le_mul_of_nonneg_left he C0.le))
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left AB (abs_nonneg _))
    _ ≤ _ := by
      change _ ≤ 6 * C * |x j - y j| * (|e y| + |x j - y j|)
      nlinarith only [mul_nonneg (mul_nonneg C0.le (abs_nonneg (x j - y j))) (abs_nonneg (e y)),
        mul_nonneg C0.le (sq_nonneg |x j - y j|)]

end
end Nonlinear
