module
public import OneSixteenth.NearAlt.Fields

@[expose] public section


/-! Near alternative: Parseval, coefficient bounds `|Ĥ(S)| ≤ 2η`, and the Jensen bound
`V₁ ≤ 8η² log(16/η) ≤ 3η`. -/
namespace FangHuang
open Finset NA
variable {n : ℕ}

namespace NA

/-- The level-one Jensen bound for a function bounded by `A` and supported on `T`:
`Σ_j φ̂({j})² ≤ 2 b² log(2A/b)`, `b = A|T|/2ⁿ`. -/
theorem jensen_one (φ : Vertex n → ℝ) (T : Finset (Vertex n)) (A b : ℝ) (hA : 0 < A)
    (hT : T.Nonempty) (h0 : ∀ x, x ∉ T → φ x = 0) (hφ : ∀ x, |φ x| ≤ A)
    (hb : b = A * T.card / 2^n) :
    ∑ j, ft φ {j} ^ 2 ≤ 2 * b^2 * Real.log (2 * A / b) := by
  obtain ⟨c, hcdef⟩ : ∃ c : Fin n → ℝ, c = fun j => ft φ {j} := ⟨_, rfl⟩
  have hWc : ∑ j, ft φ {j} ^ 2 = ∑ j, c j ^ 2 := by rw [hcdef]
  rw [hWc]
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, c j ^ 2 := ⟨_, rfl⟩
  rw [← hW]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2^n := ⟨_, rfl⟩
  have p : 0 < N := hN ▸ two_pow_pos'
  rw [← hN] at hb
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = T.card := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact_mod_cast hT.card_pos
  rw [← hτ] at hb
  have hb0 : 0 < b := by rw [hb]; positivity
  -- the linear form against φ
  have hlin : ∑ x, φ x * lin c x = N * W := by
    unfold lin
    simp_rw [mul_sum]
    rw [sum_comm, hW, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : ft φ {j} = (∑ x, φ x * chi {j} x) / N := by rw [hN]; rfl
    rw [show ∑ x, φ x * (c j * chi {j} x) = c j * ∑ x, φ x * chi {j} x by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    rw [hcdef]; simp only; rw [this]; field_simp
  have hlin2 : N * W ≤ A * ∑ x ∈ T, |lin c x| := by
    rw [← hlin, ← sum_subset (subset_univ T) (fun x _ hx => by rw [h0 x hx, zero_mul]), mul_sum]
    refine sum_le_sum fun x _ => ?_
    calc φ x * lin c x ≤ |φ x * lin c x| := le_abs_self _
      _ = |φ x| * |lin c x| := abs_mul _ _
      _ ≤ A * |lin c x| := mul_le_mul_of_nonneg_right (hφ x) (abs_nonneg _)
  -- Jensen through `y + 1 ≤ exp y`
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / b := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x ∈ T, Real.exp (t * |lin c x|) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Real.log (S / τ) := ⟨_, rfl⟩
  have hS0 : 0 < S := hS ▸ sum_pos (fun x _ => Real.exp_pos _) hT
  have hem : Real.exp m = S / τ := hm ▸ Real.exp_log (div_pos hS0 hτ0)
  have jen : t * ∑ x ∈ T, |lin c x| ≤ m * τ := by
    have h1 : ∑ x ∈ T, (t * |lin c x| - m + 1) ≤ ∑ x ∈ T, Real.exp (t * |lin c x| - m) :=
      sum_le_sum fun x _ => Real.add_one_le_exp _
    have h2 : ∑ x ∈ T, Real.exp (t * |lin c x| - m) = τ := by
      simp_rw [Real.exp_sub, ← sum_div, ← hS, hem]
      field_simp
    rw [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, ← hτ] at h1
    linarith
  have hall : S ≤ 2 * N * Real.exp (t^2 * W / 2) := by
    rw [hS]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun x _ _ => (Real.exp_pos _).le).trans ?_
    have hp := LC.sum_exp_lin_le c t
    have hm' := LC.sum_exp_lin_le c (-t)
    rw [← hW, ← hN] at hp hm'
    have : ∀ x, Real.exp (t * |lin c x|) ≤ Real.exp (t * lin c x) + Real.exp (-t * lin c x) := by
      intro x
      rcases abs_choice (lin c x) with h | h <;> rw [h]
      · linarith [Real.exp_pos (-t * lin c x)]
      · rw [show t * -lin c x = -t * lin c x by ring]; linarith [Real.exp_pos (t * lin c x)]
    refine (sum_le_sum fun x _ => this x).trans ?_
    rw [sum_add_distrib]
    rw [show (-t)^2 = t^2 by ring] at hm'
    linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (2 * A / b) := ⟨_, rfl⟩
  rw [← hℓ]
  have hmle : m ≤ ℓ + t^2 * W / 2 := by
    rw [hm, hℓ]
    have : S / τ ≤ 2 * A / b * Real.exp (t^2 * W / 2) := by
      rw [div_le_iff₀ hτ0]
      have : 2 * A / b * τ = 2 * N := by rw [hb]; field_simp
      calc S ≤ 2 * N * Real.exp (t^2 * W / 2) := hall
        _ = _ := by rw [← this]; ring
    refine (Real.log_le_log (div_pos hS0 hτ0) this).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have k : t * (N * W) ≤ A * ((ℓ + t^2 * W / 2) * τ) := by
    calc t * (N * W) ≤ t * (A * ∑ x ∈ T, |lin c x|) := mul_le_mul_of_nonneg_left hlin2 ht0.le
      _ = A * (t * ∑ x ∈ T, |lin c x|) := by ring
      _ ≤ A * (m * τ) := mul_le_mul_of_nonneg_left jen hA.le
      _ ≤ A * ((ℓ + t^2 * W / 2) * τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmle hτ0.le) hA.le
  have hAτ : A * τ = b * N := by rw [hb]; field_simp
  have k2 : N * W ≤ N * (b^2 * ℓ) + N * W / 2 := by
    have e1 : A * ((ℓ + t^2 * W / 2) * τ) = (A * τ) * (ℓ + t^2 * W / 2) := by ring
    rw [e1, hAτ, ht] at k
    have e2 : b * N * (ℓ + (1/b)^2 * W / 2) = N * (b * ℓ) + N * W / (2 * b) := by
      field_simp
    rw [e2] at k
    have := mul_le_mul_of_nonneg_left k hb0.le
    have e3 : b * (1 / b * (N * W)) = N * W := by field_simp
    have e4 : b * (N * (b * ℓ) + N * W / (2 * b)) = N * (b^2 * ℓ) + N * W / 2 := by field_simp
    rw [e3, e4] at this; exact this
  have : N * W ≤ N * (2 * b^2 * ℓ) := by linarith
  exact le_of_mul_le_mul_left this p

/-- `8η log(16/η) ≤ 3` for `0 < η ≤ 1/16`. -/
theorem log_bound (η : ℝ) (h0 : 0 < η) (h1 : 16 * η ≤ 1) : 8 * η * Real.log (16 / η) ≤ 3 := by
  have e : Real.log (16 / η) = 8 * Real.log 2 + Real.log (1 / (16 * η)) := by
    rw [show (16:ℝ) / η = 2^8 * (1 / (16 * η)) by field_simp; norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have l1 : Real.log (1 / (16 * η)) ≤ 1 / (16 * η) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have l2 := Real.log_two_lt_d9
  have l3 := Real.log_two_gt_d9
  rw [e]
  have : 8 * η * (1 / (16 * η) - 1) = 1/2 - 8 * η := by field_simp; ring
  nlinarith

variable (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool)

/-- `𝔼P = η₁+η₂+η₃+η₄`. -/
theorem ex_P (hQ : Q.card = 4) :
    ex (ind 16 (F \ cube Q c)) =
      nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4 := by
  have h := sum_fiber F Q c hQ (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [ex_ind, h]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have := eta_zero F Q c
  unfold nearEta at *
  linear_combination this

theorem abs_H (x : Vertex n) :
    |nearH F Q c x| = ind 16 (F \ cube Q c) x + ind 16 (cube Q c \ F) x := by
  unfold nearH ind
  by_cases h1 : x ∈ F <;> by_cases h2 : x ∈ cube Q c <;> simp [h1, h2]

theorem sq_H (x : Vertex n) :
    nearH F Q c x ^ 2 = 16 * (ind 16 (F \ cube Q c) x + ind 16 (cube Q c \ F) x) := by
  unfold nearH ind
  by_cases h1 : x ∈ F <;> by_cases h2 : x ∈ cube Q c <;> simp [h1, h2] <;> norm_num

theorem abs_ft_H (S : Finset (Fin n)) :
    |ft (nearH F Q c) S| ≤ ex (ind 16 (F \ cube Q c)) + etaM F Q c := by
  have : ex (ind 16 (F \ cube Q c)) + etaM F Q c = ex (fun x => |nearH F Q c x|) := by
    simp_rw [abs_H]; rw [ex_add, ex_ind, ex_ind, etaM]
  rw [this, ft, ex, ex, abs_div, abs_of_pos two_pow_pos']
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_))
    two_pow_pos'.le
  rw [abs_mul]
  have : |chi S x| = 1 := by
    have h := chi_sq S x
    have := sq_abs (chi S x)
    nlinarith [abs_nonneg (chi S x)]
  rw [this, mul_one]

end NA
end FangHuang
