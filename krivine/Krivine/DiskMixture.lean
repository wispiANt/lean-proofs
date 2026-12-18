module
public import Krivine.DiskPrimitive
public import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section
namespace Krivine.Disk

theorem mixture_bounds {ι : Type} {s : Finset ι} {p t : ι → ℝ} {μ : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) (hm : ∑ i ∈ s, p i * t i = μ) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ∀ w, ‖w‖ < Real.pi / 2 →
      HasDerivAt G (slope s p t w) w ∧
      Real.sin ‖w‖ + μ * Real.sin ‖w‖ ^ 3 / 6 ≤ ‖G w‖ ∧
      ‖G w - w‖ ≤ (1-μ) * (Real.sinh ‖w‖ / Real.cos ‖w‖)^2 * ‖w‖ / 3 := by
  choose! g h0 hd using fun i => fun hi : i ∈ s => exists_primitive (ht i hi)
  let G := fun w => ∑ i ∈ s, (p i : ℂ) * g i w
  refine ⟨G, Finset.sum_eq_zero fun i hi => by rw [h0 i hi, mul_zero], ?_⟩
  intro w hw
  refine ⟨?_, ?_, ?_⟩
  · exact HasDerivAt.fun_sum (A := fun i w => (p i:ℂ) * g i w)
      (A' := fun i => (p i:ℂ) * D (t i) w)
      (fun i hi => (hd i hi _ hw).const_mul _)
  · have hn : (G w / w).re * ‖w‖ ≤ ‖G w‖ := by
      by_cases hw0 : w = 0
      · simp [hw0]
      refine (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg w)).trans ?_
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
    refine le_trans ?_ hn
    unfold G
    rw [Finset.sum_div, Complex.re_sum, Finset.sum_mul]
    calc
      _ = ∑ i ∈ s, (p i * Real.sin ‖w‖ + p i * t i * Real.sin ‖w‖^3 / 6) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul,
          h1, hm, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_div_assoc (p i : ℂ), Complex.re_ofReal_mul]
        have h := mul_le_mul_of_nonneg_left (primitive_lower (ht i hi) (h0 i hi) (hd i hi) hw)
          (hp i hi)
        linarith only [h]
  · have he : G w - w = ∑ i ∈ s, (p i : ℂ) * (g i w - w) := by
      have hp' : ∑ i ∈ s, (p i:ℂ) = 1 := by exact_mod_cast h1
      simp only [G, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp', one_mul]
    rw [he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ s, p i * (1-t i) * (Real.sinh ‖w‖ / Real.cos ‖w‖)^2 * ‖w‖ / 3 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i hi)]
        have h := mul_le_mul_of_nonneg_left (primitive_difference (ht i hi) (h0 i hi) (hd i hi) hw)
          (hp i hi)
        linarith only [h]
      _ = _ := by
        have hsum : ∑ i ∈ s, p i * (1 - t i) = 1 - μ := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hm]
        rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, hsum]

end Krivine.Disk
