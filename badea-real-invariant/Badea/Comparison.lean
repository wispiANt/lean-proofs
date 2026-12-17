module

public import Badea.Realize
public import Minimal.Lemma2Setup

@[expose] public section

open IspMinimal
namespace Badea

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K]

/-- Compare with the auxiliary norm uniformly in the slot count.
The designated distortion L can be used in any subset of the slots. -/
theorem uniform_comparison (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (l : Fin (d+1) → ℝ),
      (∀ i, l i = 0 ∨ l i = L) → ∀ A : Pw d K →L[ℂ] Pw d K,
      ‖realize (slots g φ l) A‖ ≤ C * ‖A‖ := by
  obtain ⟨b,hb,h⟩ := g.embed.injective_iff_antilipschitz.mp g.inj
  let a := ‖LinearMap.toContinuousLinearMap (graph g φ L)‖ + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a * b, mul_pos ha (by exact_mod_cast hb), ?_⟩
  intro d l hl A
  let G := slots g φ l
  have hlo (x : Pw d K) : ‖x‖ ≤ (b : ℝ) * ‖G.embed x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_Pw, mul_pow, slots_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hx := ZeroHomClass.bound_of_antilipschitz g.embed h (x i)
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hhi (x : Pw d K) : ‖G.embed x‖ ≤ a * ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), slots_sq, mul_pow, norm_sq_Pw, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hx : ‖graph g φ L (x i)‖ ≤ a * ‖x i‖ :=
      ((LinearMap.toContinuousLinearMap (graph g φ L)).le_opNorm (x i)).trans
        (mul_le_mul_of_nonneg_right (by unfold a; linarith) (norm_nonneg _))
    rw [← mul_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    rw [graph_sq]
    rcases hl i with e|e
    · simp only [e, weight, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [e]
  apply realize_bound _ _ (by positivity)
  intro x
  calc
    _ ≤ a * ‖A x‖ := hhi _
    _ ≤ a * (‖A‖ * ((b : ℝ) * ‖G.embed x‖)) :=
      mul_le_mul_of_nonneg_left ((A.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (hlo x) (norm_nonneg _))) ha.le
    _ = _ := by ring


private theorem shift_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (z : ℂ) {r : ℝ} (hz : ‖z‖ ≤ r) (ha : ‖A‖ ≤ 1) : ‖z • A‖ ≤ r := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans hz

/- Adapted from Anthropic, PBC (2026), Minimal/Lemma2Split.lean,
norm_y_sub_Z_le, Apache-2.0. Keep the auxiliary norm of t explicit. -/
set_option synthInstance.maxHeartbeats 160000 in
omit [FiniteDimensional ℂ K] in
theorem signed_error {d : ℕ} (t : K →L[ℂ] K) (w : Fin (d+1) → ℂ) (r : ℝ)
    (h₀ : w 0 = -1) (h₁ : w (Fin.last d) = 1)
    (hw : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖w j‖ ≤ r) (κ : ℂ) (hκ : ‖κ‖ ≤ r) :
    ‖yOp t w κ - yDiag t (fun j => if j = 0 then -1 else if j = Fin.last d then 1 else 0)‖
      ≤ r * (‖t‖ + 1) := by
  have hr := (norm_nonneg _).trans hκ
  unfold yOp yDiag
  rw [add_sub_right_comm, coord_sub, mul_add, mul_one]
  refine (norm_add_le _ (κ • shift d K)).trans ?_
  apply add_le_add
  · refine norm_coord_le _ _ fun j => ?_
    rw [← sub_smul, norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases h : j = 0
    · simpa [h,h₀] using hr
    by_cases h' : j = Fin.last d
    · simp only [ite_eq_right h, ite_eq_left h']
      rw [h', h₁, sub_self, norm_zero]; exact hr
    · simpa [h, h'] using hw j h h'
  · exact shift_estimate (shift d K) κ hκ norm_shift_le


theorem choose_radius (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (L : ℝ)
    (t : K →L[ℂ] K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (d : ℕ) (l : Fin (d+1) → ℝ), (∀ i, l i = 0 ∨ l i = L) →
      ∀ w : Fin (d+1) → ℂ, w 0 = -1 → w (Fin.last d) = 1 →
      (∀ j, j ≠ 0 → j ≠ Fin.last d → ‖w j‖ ≤ r) →
      ∀ κ : ℂ, ‖κ‖ ≤ r →
      ‖realize (slots g φ l) (yOp t w κ) -
        realize (slots g φ l) (yDiag t (fun j : Fin (d+1) =>
          if j = 0 then -1 else if j = Fin.last d then 1 else 0))‖ ≤ δ := by
  obtain ⟨C,hC,h⟩ := uniform_comparison g φ L
  let r := δ / (C * (‖t‖ + 1))
  refine ⟨r, by unfold r; positivity, ?_⟩
  intro d l hl w h₀ h₁ hw κ hκ
  rw [← map_sub]
  refine (h d l hl _).trans ?_
  refine (mul_le_mul_of_nonneg_left (signed_error t w r h₀ h₁ hw κ hκ) hC.le).trans ?_
  exact le_of_eq (by unfold r; field_simp)

end Badea
