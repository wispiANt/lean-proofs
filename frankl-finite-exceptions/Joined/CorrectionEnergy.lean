module

public import Joined.Components

@[expose] public section

/-! The squared norm of the logarithmic correction in §6.1(a). -/

open scoped BigOperators

noncomputable section

namespace Diffuse

private theorem log_step_sq {L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    (Real.log (1 + (↑(j + 1) : ℝ) / L) - Real.log (1 + (j : ℝ) / L)) ^ 2 ≤
      2 * (1 / (L + j) - 1 / (L + ↑(j + 1))) := by
  let z : ℝ := L + j
  have hz : 1 ≤ z := by change 1 ≤ L + (j : ℝ); linarith [Nat.cast_nonneg (α := ℝ) j]
  have hz₀ : 0 < z := by linarith
  have hLp : 0 < L := by linarith
  have hratio : (1 + (↑(j + 1) : ℝ) / L) / (1 + (j : ℝ) / L) = 1 + 1 / z := by
    push_cast
    dsimp [z]
    field_simp
    ring
  rw [← Real.log_div (by positivity) (by positivity), hratio]
  have hlog₀ : 0 ≤ Real.log (1 + 1 / z) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / z by positivity)
  have hsq : Real.log (1 + 1 / z) ^ 2 ≤ (1 / z) ^ 2 := by
    apply (sq_le_sq₀ hlog₀ (by positivity)).2
    linarith
  apply hsq.trans
  push_cast
  rw [← show z = L + (j : ℝ) by rfl,
    show L + ((j : ℝ) + 1) = z + 1 by dsimp [z]; ring]
  have hpos : 0 < z + 1 := by positivity
  field_simp
  nlinarith

set_option maxHeartbeats 400000 in
/-- The logarithmic correction consumes at most `4 C²/(σ² L₀)` of
squared norm, uniformly in the population size. -/
theorem correction_log_norm_sq (M : ℕ) (σ C L₀ : ℝ) (hσ : σ ≠ 0) (hL : 1 ≤ L₀) :
    let f (y : ℕ) := C * Real.log (1 + (min y (M - y) : ℕ) / L₀)
    ‖correctionVec M σ f‖ ^ 2 ≤ 4 * C ^ 2 / (σ ^ 2 * L₀) := by
  intro f
  let q (j : ℕ) : ℝ := 1 / (L₀ + j) - 1 / (L₀ + ↑(j + 1))
  have hLp : 0 < L₀ := by linarith
  have hq (j : ℕ) : 0 ≤ q j := by
    dsimp [q]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have hstep (j : ℕ) (hj : j < M) :
      ((f (j + 1) - f j) / σ) ^ 2 ≤ (2 * C ^ 2 / σ ^ 2) * (q j + q (M - 1 - j)) := by
    have hco : 0 ≤ 2 * C ^ 2 / σ ^ 2 := by positivity
    have hmono (k : ℕ) :
        ((C * Real.log (1 + (↑(k + 1) : ℝ) / L₀) -
          C * Real.log (1 + (k : ℝ) / L₀)) / σ) ^ 2 ≤ (2 * C ^ 2 / σ ^ 2) * q k := by
      rw [← mul_sub, div_pow, mul_pow]
      calc
        _ = (C ^ 2 / σ ^ 2) *
              (Real.log (1 + (↑(k + 1) : ℝ) / L₀) - Real.log (1 + (k : ℝ) / L₀)) ^ 2 := by ring
        _ ≤ (C ^ 2 / σ ^ 2) * (2 * q k) :=
          mul_le_mul_of_nonneg_left (log_step_sq hL k) (by positivity)
        _ = _ := by ring
    by_cases hl : j + 1 ≤ M - (j + 1)
    · have hl' : j ≤ M - j := by omega
      simp only [f, min_eq_left hl, min_eq_left hl']
      exact (hmono j).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hq _)) hco)
    by_cases hr : M - j ≤ j
    · have hr' : M - (j + 1) ≤ j + 1 := by omega
      have hk : M - (j + 1) = M - 1 - j := by omega
      have hk' : M - j = (M - 1 - j) + 1 := by omega
      have hf₁ : f (j + 1) = C * Real.log (1 + (↑(M - 1 - j) : ℝ) / L₀) := by
        dsimp only [f]
        rw [min_eq_right hr', hk]
      have hf₂ : f j = C * Real.log (1 + (↑((M - 1 - j) + 1) : ℝ) / L₀) := by
        dsimp only [f]
        rw [min_eq_right hr, hk']
      rw [hf₁, hf₂]
      have hflip (u v : ℝ) : ((u - v) / σ) ^ 2 = ((v - u) / σ) ^ 2 := by ring
      rw [hflip]
      exact (hmono (M - 1 - j)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hq j)) hco)
    · have heq : M - (j + 1) = j := by omega
      have hj₁ : j ≤ M - j := by omega
      have hj₂ : M - (j + 1) ≤ j + 1 := by omega
      have hf₁ : f (j + 1) = f j := by
        dsimp only [f]
        rw [min_eq_right hj₂, min_eq_left hj₁, heq]
      rw [hf₁, sub_self, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg hco (add_nonneg (hq _) (hq _))
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin M, ((f (i.val + 1) - f i.val) / σ) ^ 2) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => ((f (j + 1) - f j) / σ) ^ 2) M]
  have htel : (∑ j ∈ Finset.range M, q j) ≤ 1 / L₀ := by
    dsimp [q]
    rw [Finset.sum_range_sub' (fun j : ℕ => 1 / (L₀ + j))]
    simp only [Nat.cast_zero, add_zero]
    exact sub_le_self _ (by positivity)
  have hrev : (∑ j ∈ Finset.range M, q (M - 1 - j)) = ∑ j ∈ Finset.range M, q j := by
    exact Finset.sum_range_reflect q M
  calc
    _ ≤ ∑ j ∈ Finset.range M, (2 * C ^ 2 / σ ^ 2) * (q j + q (M - 1 - j)) :=
      Finset.sum_le_sum (fun j hj => hstep j (Finset.mem_range.1 hj))
    _ = (2 * C ^ 2 / σ ^ 2) * (2 * ∑ j ∈ Finset.range M, q j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev]; ring
    _ ≤ (2 * C ^ 2 / σ ^ 2) * (2 * (1 / L₀)) := by gcongr
    _ = _ := by ring

/-- The centered logarithmic correction has the prescribed prefix sums
and a squared norm of order `r/L₀` at the paper's lower variance bound. -/
theorem correction_logarithmic (M r : ℕ) (σ C L₀ : ℝ)
    (hr : 0 < r) (hσ : 1 / (2 * (r : ℝ)) ≤ σ ^ 2) (hL : 1 ≤ L₀) :
    let f (y : ℕ) := C * Real.log (1 + (min y (M - y) : ℕ) / L₀)
    let h := correctionVec M σ f
    (∑ i : Fin M, h i) = 0 ∧
      (∀ y ≤ M, σ * inner ℝ (prefixVec M y) h = f y) ∧
      ‖h‖ ^ 2 ≤ (8 * C ^ 2) * ((r : ℝ) / L₀) := by
  intro f h
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hσ₀ : 0 < σ ^ 2 := (by positivity : 0 < 1 / (2 * (r : ℝ))).trans_le hσ
  have hσ' : σ ≠ 0 := by intro he; simp [he] at hσ₀
  obtain ⟨hzero, hprefix⟩ := correction_prefix (M := M) σ f hσ' (by simp [f]) (by simp [f])
  refine ⟨hzero, hprefix, (correction_log_norm_sq M σ C L₀ hσ' hL).trans ?_⟩
  have hLp : 0 < L₀ := by linarith
  have hrec : 1 / σ ^ 2 ≤ 2 * (r : ℝ) := by
    rw [div_le_iff₀ hσ₀]
    exact (div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ))).1 hσ |>.trans_eq (mul_comm _ _)
  calc
    _ = (4 * C ^ 2 / L₀) * (1 / σ ^ 2) := by ring
    _ ≤ (4 * C ^ 2 / L₀) * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = _ := by ring

end Diffuse
