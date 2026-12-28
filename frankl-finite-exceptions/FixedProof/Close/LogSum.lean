module

public import FixedProof.Close.Tilt

@[expose] public section

/-!
# The sum of logarithmic errors along an increasing sequence
-/

open Finset Real
open scoped BigOperators RealInnerProductSpace

namespace LastClose

/-! ## Tail bound for `∑ (a_j - a_{j-1}) log(2 + min(j, n - j))` -/

private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Icc 1 m, (1 / (j : ℝ)) ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
      have hih := ih (by omega)
      have hlog : 1 / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hp2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        rw [← Real.log_div hp2.ne' hp1.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
        have hinv : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ := by field_simp
        rw [hinv, Real.log_inv] at h
        have hsub : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma sum_rpow_neg_three_halves (M L : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Ico (M + 1) (M + 1 + L), (1 / ((j : ℝ) * √(j : ℝ))) ≤ 2 / √(M : ℝ) := by
  rcases L with _ | L
  · simp; positivity
  · suffices h : ∑ j ∈ Ico (M + 1) (M + 1 + (L + 1)), (1 / ((j : ℝ) * √(j : ℝ))) ≤
        2 / √(M : ℝ) - 2 / √((M + L + 1 : ℕ) : ℝ) by
      linarith [show 0 ≤ 2 / √((M + L + 1 : ℕ) : ℝ) by positivity]
    induction L with
    | zero =>
      simp only [add_zero, Nat.Ico_succ_singleton, sum_singleton]
      have hm0 : (0 : ℝ) < M := by exact_mod_cast hM
      have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      have hsm : 0 < √(M : ℝ) := sqrt_pos.mpr hm0
      have hsm1 : 0 < √((M + 1 : ℕ) : ℝ) := sqrt_pos.mpr hm1
      have hdiff : 2 / √(M : ℝ) - 2 / √((M + 1 : ℕ) : ℝ) =
          2 / (√(M : ℝ) * √((M + 1 : ℕ) : ℝ) * (√((M + 1 : ℕ) : ℝ) + √(M : ℝ))) := by
        have hsq : √((M + 1 : ℕ) : ℝ) ^ 2 - √(M : ℝ) ^ 2 = 1 := by
          rw [sq_sqrt hm1.le, sq_sqrt hm0.le]; push_cast; ring
        field_simp; linarith
      rw [hdiff]
      have hle1 : √(M : ℝ) ≤ √((M + 1 : ℕ) : ℝ) := sqrt_le_sqrt (by push_cast; linarith)
      have hden : √(M : ℝ) * √((M + 1 : ℕ) : ℝ) * (√((M + 1 : ℕ) : ℝ) + √(M : ℝ)) ≤
          2 * (((M + 1 : ℕ) : ℝ) * √((M + 1 : ℕ) : ℝ)) := by
        have h1 : √(M : ℝ) * √((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hle1 hsm1.le
          rwa [← sq, sq_sqrt hm1.le] at this
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    | succ L ih =>
      rw [show M + 1 + (L + 1 + 1) = (M + 1 + (L + 1)) + 1 by omega,
          sum_Ico_succ_top (by omega)]
      have hm0 : (0 : ℝ) < (M + L + 1 : ℕ) := by positivity
      have hm1 : (0 : ℝ) < (M + L + 2 : ℕ) := by positivity
      have hsm : 0 < √((M + L + 1 : ℕ) : ℝ) := sqrt_pos.mpr hm0
      have hsm1 : 0 < √((M + L + 2 : ℕ) : ℝ) := sqrt_pos.mpr hm1
      have hdiff : 2 / √((M + L + 1 : ℕ) : ℝ) - 2 / √((M + L + 2 : ℕ) : ℝ) =
          2 / (√((M + L + 1 : ℕ) : ℝ) * √((M + L + 2 : ℕ) : ℝ) *
            (√((M + L + 2 : ℕ) : ℝ) + √((M + L + 1 : ℕ) : ℝ))) := by
        have hsq : √((M + L + 2 : ℕ) : ℝ) ^ 2 - √((M + L + 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [sq_sqrt hm1.le, sq_sqrt hm0.le]; push_cast; ring
        field_simp; linarith
      have hle1 : √((M + L + 1 : ℕ) : ℝ) ≤ √((M + L + 2 : ℕ) : ℝ) :=
        sqrt_le_sqrt (by push_cast; linarith)
      have hden : √((M + L + 1 : ℕ) : ℝ) * √((M + L + 2 : ℕ) : ℝ) *
            (√((M + L + 2 : ℕ) : ℝ) + √((M + L + 1 : ℕ) : ℝ)) ≤
          2 * (((M + L + 2 : ℕ) : ℝ) * √((M + L + 2 : ℕ) : ℝ)) := by
        have h1 : √((M + L + 1 : ℕ) : ℝ) * √((M + L + 2 : ℕ) : ℝ) ≤ ((M + L + 2 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hle1 hsm1.le
          rwa [← sq, sq_sqrt hm1.le] at this
        nlinarith
      have hstep : 1 / (((M + L + 2 : ℕ) : ℝ) * √((M + L + 2 : ℕ) : ℝ)) ≤
          2 / √((M + L + 1 : ℕ) : ℝ) - 2 / √((M + L + 2 : ℕ) : ℝ) := by
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      rw [show M + 1 + (L + 1) = M + L + 2 by omega] at *
      rw [show M + (L + 1) + 1 = M + L + 2 by omega]; linarith

private lemma min_tau_inv_sqrt_mul_log {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (m : ℕ) :
    min τ (1 / √((m : ℝ) + 1)) * Real.log (2 + m) ≤ τ * (3 + 2 * Real.log (1 / τ)) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_inv_nn : 0 ≤ Real.log (1 / τ) :=
    Real.log_nonneg ((one_le_div hτ0).mpr hτ1)
  have h2m_le : 2 + (m : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  by_cases hcase : (m : ℝ) + 1 ≤ 1 / τ ^ 2
  · have hlogm : Real.log (2 + m) ≤ 1 + 2 * Real.log (1 / τ) := by
      calc Real.log (2 + m) ≤ Real.log (2 * (1 / τ ^ 2)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (1 / τ ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 1 + 2 * Real.log (1 / τ) := by
            rw [show (1 / τ ^ 2 : ℝ) = (1 / τ) ^ 2 by ring, Real.log_pow]; norm_num; linarith
    calc min τ (1 / √((m : ℝ) + 1)) * Real.log (2 + m)
        ≤ τ * (1 + 2 * Real.log (1 / τ)) :=
          mul_le_mul (min_le_left _ _) hlogm
            (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) hτ0.le
      _ ≤ τ * (3 + 2 * Real.log (1 / τ)) := by nlinarith
  · push Not at hcase
    set u : ℝ := τ * √((m : ℝ) + 1)
    have hu1 : 1 < u := by
      have : 1 < u ^ 2 := by
        dsimp only [u]; rw [mul_pow, sq_sqrt (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < τ ^ 2)).mp hcase; linarith
      nlinarith [show 0 ≤ u by positivity]
    have hu_eq : (m : ℝ) + 1 = u ^ 2 / τ ^ 2 := by
      dsimp only [u]; rw [mul_pow, sq_sqrt (by positivity)]; field_simp
    have hlogm : Real.log (2 + m) ≤ 1 + 2 * u + 2 * Real.log (1 / τ) := by
      calc Real.log (2 + m) ≤ Real.log (2 * (u ^ 2 / τ ^ 2)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (u ^ 2) + Real.log (1 / τ ^ 2) := by
            rw [show 2 * (u ^ 2 / τ ^ 2) = 2 * u ^ 2 * (1 / τ ^ 2) by ring,
                Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by norm_num) (by positivity)]
        _ = Real.log 2 + 2 * Real.log u + 2 * Real.log (1 / τ) := by
            rw [Real.log_pow, show (1 / τ ^ 2 : ℝ) = (1 / τ) ^ 2 by ring, Real.log_pow]; norm_num
        _ ≤ 1 + 2 * u + 2 * Real.log (1 / τ) := by
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < u); linarith
    have hbm : min τ (1 / √((m : ℝ) + 1)) ≤ τ / u :=
      (min_le_right _ _).trans_eq (by dsimp only [u]; field_simp)
    calc min τ (1 / √((m : ℝ) + 1)) * Real.log (2 + m)
        ≤ (τ / u) * (1 + 2 * u + 2 * Real.log (1 / τ)) :=
          mul_le_mul hbm hlogm (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity)
      _ = τ * (2 + (1 + 2 * Real.log (1 / τ)) / u) := by field_simp; ring
      _ ≤ τ * (2 + (1 + 2 * Real.log (1 / τ))) := by
          gcongr; exact div_le_self (by linarith) hu1.le
      _ = τ * (3 + 2 * Real.log (1 / τ)) := by ring

private lemma one_side_abel_exact {m : ℕ} (b : ℕ → ℝ) (hm : 1 ≤ m) :
    b (m - 1) * Real.log (2 + (m - 1 : ℕ)) + ∑ j ∈ Ico 1 m, (b (j - 1) - b j) * Real.log (2 + j) =
      b 0 * Real.log 2 +
      ∑ j ∈ range (m - 1), b j * (Real.log (2 + (j + 1 : ℕ)) - Real.log (2 + j)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [sum_Ico_succ_top (by omega : 1 ≤ k + 1), show k + 1 + 1 - 1 = k + 1 by omega, sum_range_succ]
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih
      push_cast at hih ⊢; linarith

private lemma one_side_abel_bound {m : ℕ} (b : ℕ → ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hnn : ∀ i < m, 0 ≤ b i) (hbd : ∀ i < m, b i ≤ min τ (1 / √((i : ℝ) + 1))) :
    ∑ j ∈ Ico 1 m, (b (j - 1) - b j) * Real.log (2 + j) ≤ τ * (8 + 4 * Real.log (1 / τ)) := by
  rcases m with _ | m
  · rw [Ico_eq_empty (by simp), sum_empty]
    exact mul_nonneg hτ0.le (by linarith [Real.log_nonneg ((one_le_div hτ0).mpr hτ1)])
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hex := one_side_abel_exact b (by omega : 1 ≤ m + 1)
  simp only [Nat.add_sub_cancel] at hex
  have hstep_log : ∀ j : ℕ, Real.log (2 + (j + 1 : ℕ)) - Real.log (2 + j) ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have hp1 : (0 : ℝ) < 2 + j := by positivity
    have hp2 : (0 : ℝ) < 2 + (j + 1 : ℕ) := by positivity
    rw [← Real.log_div hp2.ne' hp1.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
    have hdiff : (2 + ((j + 1 : ℕ) : ℝ)) / (2 + j) - 1 = 1 / (2 + j) := by
      push_cast; field_simp; ring
    rw [hdiff] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hsum_bd : ∑ j ∈ range m, b j * (Real.log (2 + (j + 1 : ℕ)) - Real.log (2 + j)) ≤
      τ * (4 + 2 * Real.log (1 / τ)) := by
    have h1 : ∑ j ∈ range m, b j * (Real.log (2 + (j + 1 : ℕ)) - Real.log (2 + j)) ≤
        ∑ j ∈ Icc 1 m, min τ (1 / √(j : ℝ)) / (j : ℝ) := by
      have hrw : ∑ j ∈ Icc 1 m, min τ (1 / √(j : ℝ)) / (j : ℝ) =
          ∑ j ∈ range m, min τ (1 / √((j : ℝ) + 1)) / ((j : ℝ) + 1) := by
        refine sum_bij (fun j _ => j - 1) (fun j hj => by simp at hj ⊢; omega)
          (fun j1 hj1 j2 hj2 heq => by simp at hj1 hj2; omega)
          (fun k hk => by simp at hk; exact ⟨k + 1, by simp; omega, by omega⟩)
          (fun j hj => by
            simp at hj; have : ((j - 1 : ℕ) : ℝ) + 1 = j := by exact_mod_cast (by omega : j - 1 + 1 = j)
            rw [this])
      rw [hrw]
      refine sum_le_sum fun j hj => ?_
      have hjl : j < m := mem_range.mp hj
      calc b j * (Real.log (2 + (j + 1 : ℕ)) - Real.log (2 + j))
          ≤ b j * (1 / ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hstep_log j) (hnn j (by omega))
        _ = b j / ((j : ℝ) + 1) := by ring
        _ ≤ min τ (1 / √((j : ℝ) + 1)) / ((j : ℝ) + 1) :=
            div_le_div_of_nonneg_right (hbd j (by omega)) (by positivity)
    set M : ℕ := ⌊1 / τ ^ 2⌋₊
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (by positivity : 0 < τ ^ 2)).mpr (by nlinarith))
    have hM_le : (M : ℝ) ≤ 1 / τ ^ 2 := Nat.floor_le (by positivity)
    have hM_gt : 1 / τ ^ 2 - 1 ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (1 / τ ^ 2)]
    have hsplit : ∑ j ∈ Icc 1 m, min τ (1 / √(j : ℝ)) / (j : ℝ) ≤
        ∑ j ∈ Icc 1 M, τ / (j : ℝ) + ∑ j ∈ Ico (M + 1) (M + 1 + m), (1 / ((j : ℝ) * √(j : ℝ))) := by
      have hsub : Icc 1 m ⊆ Icc 1 M ∪ Ico (M + 1) (M + 1 + m) := fun j hj => by
        simp only [mem_Icc, mem_union, mem_Ico] at hj ⊢; omega
      have hdisj : Disjoint (Icc 1 M) (Ico (M + 1) (M + 1 + m)) := by
        rw [disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
      calc ∑ j ∈ Icc 1 m, min τ (1 / √(j : ℝ)) / (j : ℝ)
          ≤ ∑ j ∈ Icc 1 M ∪ Ico (M + 1) (M + 1 + m), min τ (1 / √(j : ℝ)) / (j : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
        _ = ∑ j ∈ Icc 1 M, min τ (1 / √(j : ℝ)) / (j : ℝ) +
            ∑ j ∈ Ico (M + 1) (M + 1 + m), min τ (1 / √(j : ℝ)) / (j : ℝ) := sum_union hdisj
        _ ≤ _ := add_le_add
            (sum_le_sum fun j _ => div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
            (sum_le_sum fun j _ =>
              (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by ring))
    have hpart1 : ∑ j ∈ Icc 1 M, τ / (j : ℝ) ≤ τ * (1 + 2 * Real.log (1 / τ)) := by
      rw [show ∑ j ∈ Icc 1 M, τ / (j : ℝ) = τ * ∑ j ∈ Icc 1 M, (1 / (j : ℝ)) by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ hτ0.le
      calc ∑ j ∈ Icc 1 M, (1 / (j : ℝ)) ≤ 1 + Real.log M := harmonic_le_one_add_log M hM_ge1
        _ ≤ 1 + Real.log (1 / τ ^ 2) := by
            gcongr
        _ = 1 + 2 * Real.log (1 / τ) := by
            rw [show (1 / τ ^ 2 : ℝ) = (1 / τ) ^ 2 by ring, Real.log_pow]; norm_num
    have hpart2 : ∑ j ∈ Ico (M + 1) (M + 1 + m), (1 / ((j : ℝ) * √(j : ℝ))) ≤ 2 * √2 * τ := by
      refine (sum_rpow_neg_three_halves M m hM_ge1).trans ?_
      have hhalf : 1 / (2 * τ ^ 2) ≤ (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_ge1
        have h2 : 1 / (2 * τ ^ 2) = (1 / τ ^ 2) / 2 := by ring
        linarith
      have hrt : 1 / (√2 * τ) ≤ √(M : ℝ) := by
        have : 1 / (√2 * τ) = √(1 / (2 * τ ^ 2)) := by
          rw [sqrt_div zero_le_one, sqrt_one, sqrt_mul (by norm_num), sqrt_sq hτ0.le]
        rw [this]; exact sqrt_le_sqrt hhalf
      rw [div_le_iff₀ (sqrt_pos.mpr (by exact_mod_cast hM_ge1))]
      have := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 2 * √2 * τ)
      field_simp at this ⊢; linarith
    have h2sq : 2 * √2 ≤ 3 := by
      have h : (2 * √2) ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
      nlinarith [sqrt_nonneg (2 : ℝ)]
    nlinarith [h1.trans hsplit]
  have hbm_nn : 0 ≤ b m * Real.log (2 + m) :=
    mul_nonneg (hnn m (by omega)) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hb0 : b 0 * Real.log 2 ≤ τ * 1 :=
    mul_le_mul ((hbd 0 (by omega)).trans (min_le_left _ _)) (by linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]) hlog2_nn hτ0.le
  have hL : 0 ≤ τ * Real.log (1 / τ) := mul_nonneg hτ0.le (Real.log_nonneg ((one_le_div hτ0).mpr hτ1))
  linarith

/-- Full two-sided tail bound: for nondecreasing `a : Fin n → ℝ` with `∑ a = 0`,
`∑ a² = 1`, `∀ i, |a i| ≤ τ`, `0 < τ ≤ 1`:
`∑_{j=1}^{n-1} (a_j - a_{j-1}) * log(2 + min(j, n - j)) ≤ τ * (24 + 12 * log(1/τ))`. -/
theorem sum_diff_log_le {n : ℕ} (a : Fin n → ℝ) (hmono : Monotone a)
    (hsum : ∑ i, a i = 0) (hnorm : ∑ i, a i ^ 2 = 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hmax : ∀ i, |a i| ≤ τ) :
    ∑ j ∈ Ico 1 n, (extF a j - extF a (j - 1)) *
        Real.log (2 + min (j : ℝ) ((n : ℝ) - j)) ≤ τ * (24 + 12 * Real.log (1 / τ)) := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; have := Nat.eq_zero_of_le_zero h; subst this; simp at hnorm
  have ha0_neg : a ⟨0, hn_pos⟩ < 0 := by
    by_contra h; push Not at h
    have hall : ∀ i : Fin n, 0 ≤ a i := fun i => h.trans (hmono (Nat.zero_le i.val))
    have hzero : ∀ i : Fin n, a i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun k _ => hall k).mp hsum i (mem_univ i)
    simp [hzero] at hnorm
  have han_pos : 0 < a ⟨n - 1, by omega⟩ := by
    by_contra h; push Not at h
    have hall : ∀ i : Fin n, 0 ≤ -a i := fun i =>
      neg_nonneg.mpr ((hmono (show i ≤ ⟨n - 1, by omega⟩ by change i.val ≤ n - 1; omega)).trans h)
    have hzero : ∀ i : Fin n, a i = 0 := fun i => by
      linarith [(sum_eq_zero_iff_of_nonneg fun k _ => hall k).mp (by simp [hsum]) i (mem_univ i)]
    simp [hzero] at hnorm
  have hex : ∃ k : ℕ, ∃ hk : k < n, 0 ≤ a ⟨k, hk⟩ := ⟨n - 1, by omega, han_pos.le⟩
  classical
  let p0 : ℕ := Nat.find hex
  obtain ⟨hp0_lt, hp0_nn⟩ := Nat.find_spec hex
  have hp0_ge1 : 1 ≤ p0 := by
    by_contra h; push Not at h
    have : p0 = 0 := by omega
    rw [show (⟨p0, hp0_lt⟩ : Fin n) = ⟨0, hn_pos⟩ from Fin.ext this] at hp0_nn
    linarith
  have hlt_neg : ∀ k : ℕ, k < p0 → ∀ hk : k < n, a ⟨k, hk⟩ < 0 := fun k hk hkn => by
    by_contra hc; push Not at hc
    exact Nat.find_min hex hk ⟨hkn, hc⟩
  let bL : ℕ → ℝ := fun i => if i < p0 then -extF a i else 0
  let bR : ℕ → ℝ := fun i => if i < n - p0 then extF a (n - 1 - i) else 0
  have hbL_nn : ∀ i < p0, 0 ≤ bL i := fun i hi => by
    simp only [bL, ite_eq_left hi, extF_of_lt a (by omega : i < n)]
    linarith [hlt_neg i hi (by omega)]
  have hbR_nn : ∀ i < n - p0, 0 ≤ bR i := fun i hi => by
    simp only [bR, ite_eq_left hi, extF_of_lt a (by omega : n - 1 - i < n)]
    exact hp0_nn.trans (hmono (show (⟨p0, hp0_lt⟩ : Fin n) ≤ ⟨n - 1 - i, by omega⟩ by
      change p0 ≤ n - 1 - i; omega))
  have hbL_bd : ∀ i < p0, bL i ≤ min τ (1 / √((i : ℝ) + 1)) := fun i hi => by
    refine le_min ?_ ?_
    · simp only [bL, ite_eq_left hi, extF_of_lt a (by omega : i < n)]
      linarith [(abs_le.mp (hmax ⟨i, by omega⟩)).1]
    · have hsq : ((i : ℝ) + 1) * bL i ^ 2 ≤ 1 := by
        let S : Finset (Fin n) := univ.filter fun k => k.val ≤ i
        have hScard : S.card = i + 1 := by
          have : S = Last.inside n (i + 1) := by ext k; simp [S, Last.inside, Nat.lt_succ_iff]
          rw [this, card_inside (by omega)]
        calc ((i : ℝ) + 1) * bL i ^ 2 = ∑ _k ∈ S, bL i ^ 2 := by
              rw [sum_const, hScard, nsmul_eq_mul]; push_cast; ring
          _ ≤ ∑ k ∈ S, a k ^ 2 := sum_le_sum fun k hk => by
              have hki : k.val ≤ i := (mem_filter.mp hk).2
              simp only [bL, ite_eq_left hi, extF_of_lt a (by omega : i < n), neg_sq]
              have h1 : a k ≤ a ⟨i, by omega⟩ := hmono hki
              have h2 : a ⟨i, by omega⟩ < 0 := hlt_neg i hi (by omega)
              nlinarith
          _ ≤ ∑ k : Fin n, a k ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
          _ = 1 := hnorm
      rw [le_div_iff₀ (sqrt_pos.mpr (by positivity))]
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [mul_pow, sq_sqrt (by positivity), one_pow]; linarith
  have hbR_bd : ∀ i < n - p0, bR i ≤ min τ (1 / √((i : ℝ) + 1)) := fun i hi => by
    refine le_min ?_ ?_
    · simp only [bR, ite_eq_left hi, extF_of_lt a (by omega : n - 1 - i < n)]
      exact (abs_le.mp (hmax ⟨n - 1 - i, by omega⟩)).2
    · have hsq : ((i : ℝ) + 1) * bR i ^ 2 ≤ 1 := by
        let S : Finset (Fin n) := univ.filter fun k => n - 1 - i ≤ k.val
        have hScard : S.card = i + 1 := by
          have e : S = (Last.inside n (n - 1 - i))ᶜ := by
            ext k; simp only [S, mem_filter, mem_univ, true_and, mem_compl, Last.inside]; omega
          rw [e, card_compl, Fintype.card_fin, card_inside (by omega)]; omega
        calc ((i : ℝ) + 1) * bR i ^ 2 = ∑ _k ∈ S, bR i ^ 2 := by
              rw [sum_const, hScard, nsmul_eq_mul]; push_cast; ring
          _ ≤ ∑ k ∈ S, a k ^ 2 := sum_le_sum fun k hk => by
              have hki : n - 1 - i ≤ k.val := (mem_filter.mp hk).2
              simp only [bR, ite_eq_left hi, extF_of_lt a (by omega : n - 1 - i < n)]
              have h1 : 0 ≤ a ⟨n - 1 - i, by omega⟩ :=
                hp0_nn.trans (hmono (show (⟨p0, hp0_lt⟩ : Fin n) ≤ ⟨n - 1 - i, by omega⟩ by
                  change p0 ≤ n - 1 - i; omega))
              have h2 : a ⟨n - 1 - i, by omega⟩ ≤ a k := hmono hki
              nlinarith
          _ ≤ ∑ k : Fin n, a k ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
          _ = 1 := hnorm
      rw [le_div_iff₀ (sqrt_pos.mpr (by positivity))]
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [mul_pow, sq_sqrt (by positivity), one_pow]; linarith
  let f : ℕ → ℝ := fun j => (extF a j - extF a (j - 1)) * Real.log (2 + min (j : ℝ) ((n : ℝ) - j))
  have hsplit : ∑ j ∈ Ico 1 n, f j = ∑ j ∈ Ico 1 p0, f j + f p0 + ∑ j ∈ Ico (p0 + 1) n, f j := by
    have h1 := sum_Ico_consecutive f hp0_ge1 hp0_lt.le
    have h2 := sum_eq_sum_Ico_succ_bot hp0_lt f
    linarith
  have hL_bd : ∑ j ∈ Ico 1 p0, f j ≤ τ * (8 + 4 * Real.log (1 / τ)) := by
    refine le_trans (sum_le_sum fun j hj => ?_) (one_side_abel_bound bL hτ0 hτ1 hbL_nn hbL_bd)
    have hj1 := (mem_Ico.mp hj).1; have hj2 := (mem_Ico.mp hj).2
    have hd_eq : extF a j - extF a (j - 1) = bL (j - 1) - bL j := by
      simp only [bL, ite_eq_left (by omega : j - 1 < p0), ite_eq_left hj2]; ring
    have hd_nn : 0 ≤ extF a j - extF a (j - 1) := by
      simp only [extF_of_lt a (by omega : j < n), extF_of_lt a (by omega : j - 1 < n)]
      exact sub_nonneg.mpr (hmono (show (⟨j - 1, by omega⟩ : Fin n) ≤ ⟨j, by omega⟩ by change j - 1 ≤ j; omega))
    dsimp only [f]; rw [hd_eq]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by linarith)
    · have hjn : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
      have : (0 : ℝ) ≤ min (j : ℝ) ((n : ℝ) - j) := le_min (Nat.cast_nonneg _) (by linarith)
      linarith
    · linarith [min_le_left (j : ℝ) ((n : ℝ) - j)]
  have hR_bd : ∑ j ∈ Ico (p0 + 1) n, f j ≤ τ * (8 + 4 * Real.log (1 / τ)) := by
    have h1 : ∑ j ∈ Ico (p0 + 1) n, f j ≤ ∑ k ∈ Ico 1 (n - p0), (bR (k - 1) - bR k) * Real.log (2 + k) := by
      calc ∑ j ∈ Ico (p0 + 1) n, f j
          ≤ ∑ j ∈ Ico (p0 + 1) n, (extF a j - extF a (j - 1)) * Real.log (2 + ((n - j : ℕ) : ℝ)) := by
            refine sum_le_sum fun j hj => ?_
            have hj2 := (mem_Ico.mp hj).2
            have hd_nn : 0 ≤ extF a j - extF a (j - 1) := by
              simp only [extF_of_lt a hj2, extF_of_lt a (by omega : j - 1 < n)]
              exact sub_nonneg.mpr (hmono (show (⟨j - 1, by omega⟩ : Fin n) ≤ ⟨j, hj2⟩ by change j - 1 ≤ j; omega))
            refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hd_nn
            · have hjn : (j : ℝ) < n := by exact_mod_cast hj2
              have : (0 : ℝ) ≤ min (j : ℝ) ((n : ℝ) - j) := le_min (Nat.cast_nonneg _) (by linarith)
              linarith
            · rw [Nat.cast_sub hj2.le]; linarith [min_le_right (j : ℝ) ((n : ℝ) - j)]
        _ = ∑ k ∈ Ico 1 (n - p0), (bR (k - 1) - bR k) * Real.log (2 + k) := by
            refine sum_bij (fun j _ => n - j) (fun j hj => by simp at hj ⊢; omega)
              (fun j1 hj1 j2 hj2 heq => by simp at hj1 hj2; omega)
              (fun k hk => by simp at hk; exact ⟨n - k, by simp; omega, by omega⟩)
              (fun j hj => ?_)
            have hj1 := (mem_Ico.mp hj).1; have hj2 := (mem_Ico.mp hj).2
            simp only [bR, ite_eq_left (by omega : n - j - 1 < n - p0), ite_eq_left (by omega : n - j < n - p0)]
            rw [show n - 1 - (n - j - 1) = j by omega, show n - 1 - (n - j) = j - 1 by omega]
    exact h1.trans (one_side_abel_bound bR hτ0 hτ1 hbR_nn hbR_bd)
  have hmid_bd : f p0 ≤ τ * (8 + 4 * Real.log (1 / τ)) := by
    have hlog_step : ∀ k : ℕ, 1 ≤ k →
        Real.log (2 + (k : ℝ)) ≤ Real.log (2 + ((k - 1 : ℕ) : ℝ)) + 1 := fun k hk => by
      have hkr : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (k - 1) + 1)
      have h1 : Real.log (2 + k) - Real.log (2 + ((k - 1 : ℕ) : ℝ)) =
          Real.log ((2 + k) / (2 + ((k - 1 : ℕ) : ℝ))) :=
        (Real.log_div (by positivity) (by positivity)).symm
      have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 + k) / (2 + ((k - 1 : ℕ) : ℝ)))
      have h3 : (2 + (k : ℝ)) / (2 + ((k - 1 : ℕ) : ℝ)) - 1 = 1 / (2 + ((k - 1 : ℕ) : ℝ)) := by
        rw [hkr]; field_simp; ring
      have h4 : 1 / (2 + ((k - 1 : ℕ) : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (k - 1)])
      linarith
    have hpos_m : 0 < 2 + min (p0 : ℝ) ((n : ℝ) - p0) := by
      have hpn : (p0 : ℝ) < n := by exact_mod_cast hp0_lt
      have : (0 : ℝ) ≤ min (p0 : ℝ) ((n : ℝ) - p0) := le_min (Nat.cast_nonneg _) (by linarith)
      linarith
    have hlog_l : Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0)) ≤ Real.log (2 + ((p0 - 1 : ℕ) : ℝ)) + 1 :=
      (Real.log_le_log hpos_m (by linarith [min_le_left (p0 : ℝ) ((n : ℝ) - p0)])).trans (hlog_step p0 hp0_ge1)
    have hlog_r : Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0)) ≤ Real.log (2 + ((n - p0 - 1 : ℕ) : ℝ)) + 1 := by
      have h1 : Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0)) ≤ Real.log (2 + ((n - p0 : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hp0_lt.le]; exact Real.log_le_log hpos_m (by linarith [min_le_right (p0 : ℝ) ((n : ℝ) - p0)])
      exact h1.trans (hlog_step (n - p0) (by omega))
    have hL1 : bL (p0 - 1) * Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0)) ≤ τ * (4 + 2 * Real.log (1 / τ)) := by
      have h1 := min_tau_inv_sqrt_mul_log hτ0 hτ1 (p0 - 1)
      have h2 := hbL_bd (p0 - 1) (by omega)
      have h3 := hbL_nn (p0 - 1) (by omega)
      calc bL (p0 - 1) * Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0))
          ≤ bL (p0 - 1) * (Real.log (2 + ((p0 - 1 : ℕ) : ℝ)) + 1) := mul_le_mul_of_nonneg_left hlog_l h3
        _ = bL (p0 - 1) * Real.log (2 + ((p0 - 1 : ℕ) : ℝ)) + bL (p0 - 1) := by ring
        _ ≤ min τ (1 / √(((p0 - 1 : ℕ) : ℝ) + 1)) * Real.log (2 + ((p0 - 1 : ℕ) : ℝ)) + τ :=
            add_le_add (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (p0 - 1)])))
              (h2.trans (min_le_left _ _))
        _ ≤ _ := by linarith
    have hR1 : bR (n - p0 - 1) * Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0)) ≤ τ * (4 + 2 * Real.log (1 / τ)) := by
      have h1 := min_tau_inv_sqrt_mul_log hτ0 hτ1 (n - p0 - 1)
      have h2 := hbR_bd (n - p0 - 1) (by omega)
      have h3 := hbR_nn (n - p0 - 1) (by omega)
      calc bR (n - p0 - 1) * Real.log (2 + min (p0 : ℝ) ((n : ℝ) - p0))
          ≤ bR (n - p0 - 1) * (Real.log (2 + ((n - p0 - 1 : ℕ) : ℝ)) + 1) := mul_le_mul_of_nonneg_left hlog_r h3
        _ = bR (n - p0 - 1) * Real.log (2 + ((n - p0 - 1 : ℕ) : ℝ)) + bR (n - p0 - 1) := by ring
        _ ≤ min τ (1 / √(((n - p0 - 1 : ℕ) : ℝ) + 1)) * Real.log (2 + ((n - p0 - 1 : ℕ) : ℝ)) + τ :=
            add_le_add (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n - p0 - 1)])))
              (h2.trans (min_le_left _ _))
        _ ≤ _ := by linarith
    have heq_m : extF a p0 - extF a (p0 - 1) = bR (n - p0 - 1) + bL (p0 - 1) := by
      simp only [bL, ite_eq_left (by omega : p0 - 1 < p0), bR, ite_eq_left (by omega : n - p0 - 1 < n - p0)]
      rw [show n - 1 - (n - p0 - 1) = p0 by omega]; ring
    dsimp only [f]; rw [heq_m, add_mul]; linarith
  change ∑ j ∈ Ico 1 n, f j ≤ _; linarith

end LastClose
