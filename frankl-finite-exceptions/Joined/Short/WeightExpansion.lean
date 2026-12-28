module

public import Joined.Short.Atoms

@[expose] public section

/-! Two-sided form of fact (iii): `W_j / W_0 = φ(j/P) + ell j` up to the errors of 30.2. -/

open Finset Filter Window WindowRanks
open scoped Topology

namespace WindowShort

/-- The error of the expansion of the rank weights, as a function of `|j|`. -/
noncomputable def weightError {a : Parameters} (b : Split a) (x : ℝ) : ℝ :=
  x / b.K + x^3 / (b.K : ℝ)^2 + (b.α + b.β) * x^2 / b.K + (b.α + b.β)^2 * x^2 +
    (b.α + b.β) * x^3 / b.K

/-- Elementary form of the expansion. -/
theorem exp_expansion {u y ρ B : ℝ} (hu : 0 ≤ u) (hB : |y + ρ| ≤ B) :
    |Real.exp (-u + y + ρ) - Real.exp (-u) - y| ≤ |ρ| + Real.exp B * (y + ρ)^2 + |y| * u := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hB
  have h₁ : |Real.exp (y + ρ) - 1 - (y + ρ)| ≤ Real.exp B * (y + ρ)^2 := by
    let z := y + ρ
    change |Real.exp z - 1 - z| ≤ _ * z^2
    have hz : ‖(z : ℂ)‖ = |z| := by simp
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 2
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [hz] at h
    have e : ‖Complex.exp z - (1 + z)‖ = |Real.exp z - 1 - z| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      congr 1; ring
    rw [e] at h
    refine h.trans ?_
    rw [sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) (sq_nonneg _)
  have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he₀ := Real.exp_pos (-u)
  have h₂ : |Real.exp (-u) - 1| ≤ u := by
    rw [abs_of_nonpos (by linarith)]
    have := Real.add_one_le_exp (-u)
    linarith
  have hsplit : Real.exp (-u + y + ρ) - Real.exp (-u) - y =
      Real.exp (-u) * (Real.exp (y + ρ) - 1 - (y + ρ)) + Real.exp (-u) * ρ +
        y * (Real.exp (-u) - 1) := by
    rw [add_assoc, Real.exp_add]; ring
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos he₀]
  have k₁ := mul_le_mul he h₁ (abs_nonneg _) zero_le_one
  have k₂ := mul_le_mul_of_nonneg_right he (abs_nonneg ρ)
  have k₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg y)
  linarith

/-- Assembly of the error terms. -/
theorem assemble_errors {C₁ F V p t₂ t₃ Q W R : ℝ} (hC : 0 ≤ C₁) (hF : 0 ≤ F) (hp : 0 ≤ p)
    (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) (hR : R ≤ C₁ * p)
    (hQ : Q ≤ 8 * t₂ + 6 * C₁^2 * p) (hW : W ≤ 6 * t₃) (hV : V = p + t₂ + t₃) :
    R + F * Q + W ≤ (C₁ + F * (8 + 6 * C₁^2) + 6) * V := by
  have k := mul_le_mul_of_nonneg_left hQ hF
  have m₁ : 0 ≤ C₁ * (t₂ + t₃) := by positivity
  have m₂ : 0 ≤ F * (8 * p + 6 * C₁^2 * t₂) := by positivity
  have m₃ : 0 ≤ F * ((8 + 6 * C₁^2) * t₃) := by positivity
  rw [hV]
  linarith

theorem square_bound {C₁ y ρ z p : ℝ} (hy : |y| ≤ 2 * z) (hρ : |ρ| ≤ C₁ * p)
    (hC : 0 ≤ C₁) (hρ' : |ρ| ≤ 3 * C₁) : (y + ρ)^2 ≤ 8 * z^2 + 6 * C₁^2 * p := by
  have t₁ : (y + ρ)^2 ≤ 2 * |y|^2 + 2 * |ρ|^2 := by
    rw [sq_abs, sq_abs]; nlinarith [sq_nonneg (y - ρ)]
  have t₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have t₃ : |ρ|^2 ≤ 3 * C₁ * (C₁ * p) := by
    rw [sq]; exact mul_le_mul hρ' hρ (abs_nonneg _) (by positivity)
  linarith

set_option maxHeartbeats 400000 in
theorem location_weight_expansion {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ j : ℤ,
      let b := Split.pure (s.params i) (K i)
      |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) → 0 < b.W 0 ∧
        |b.W j / b.W 0 - Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) - b.ell * j| ≤
          C * weightError b |(j : ℝ)| := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  obtain ⟨c₀, C₁, hc₀, hC₁, hExp⟩ := rank_ratios.2.2 (1/3) (by norm_num)
  have hExp := (hExp s K hs hLoc.1 hA).1
  have hPT := location_scale_tendsto hs hCase hLoc
  have hWin := ((tendsto_rpow_atTop (show (0 : ℝ) < 17/20 by norm_num)).comp hPT).eventually_ge_atTop
    c₀⁻¹
  have hEll := (log_odds_rate hs hLoc.1 hA).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  let B := 2 + 3 * C₁
  let Y := C₁ + Real.exp B * (8 + 6 * C₁^2) + 6
  refine ⟨Y, by positivity, ?_⟩
  filter_upwards [hExp, hWin, location_feasible hs hCase hLoc, hEll,
    location_slope_small hs hCase hLoc, location_cStar_bounds hs hCase hLoc,
    (central_scale hs hLoc.1 hA).2] with i hExp hWin hFeas hEll hSlope hStar hSc j
  let b := Split.pure (s.params i) (K i)
  change |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) → 0 < b.W 0 ∧
    |b.W j / b.W 0 - Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) - b.ell * j| ≤
      Y * weightError b |(j : ℝ)|
  intro hj
  obtain ⟨hm, hKd, hP, hP₂, h3, _, hFeas⟩ := hFeas
  change b.m ≤ (s.params i).n at hm
  change b.K ≤ (s.params i).d at hKd
  change 1 ≤ b.P at hP
  change b.P ^ 2 = b.K at hP₂
  change c₀⁻¹ ≤ b.P ^ (17/20 : ℝ) at hWin
  obtain ⟨hl₀, hl, hα, hβ, hαβ⟩ := hSlope
  change 0 ≤ b.ell at hl₀
  change 0 < b.α at hα
  change 0 < b.β at hβ
  change b.α + b.β ≤ b.P ^ (-(3/2) : ℝ) at hαβ
  have hP₀ : 0 < b.P := zero_lt_one.trans_le hP
  have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
  have hK₁ : (1 : ℝ) ≤ b.K := by rw [← hP₂]; exact one_le_pow₀ hP
  have hW0 : 0 < b.W 0 := hSc.2.2.2.1
  refine ⟨hW0, ?_⟩
  let r := b.α + b.β
  have hr : 0 < r := add_pos hα hβ
  have hlr : b.ell ≤ 2 * r := ((div_lt_iff₀ hr).mp hEll).le
  let x := |(j : ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hxsq : (j : ℝ)^2 = x^2 := (sq_abs _).symm
  have hpos : 0 < b.P ^ (23/20 : ℝ) := Real.rpow_pos_of_pos hP₀ _
  have hsplit : b.P ^ (23/20 : ℝ) * b.P ^ (17/20 : ℝ) = b.K := by
    rw [← Real.rpow_add hP₀, ← hP₂, ← Real.rpow_natCast]
    norm_num
  have hjK : |(j : ℝ)| ≤ c₀ * (K i : ℝ) := by
    refine hj.trans ?_
    change _ ≤ c₀ * (b.K : ℝ)
    rw [← hsplit]
    have h := mul_le_mul_of_nonneg_left hWin (mul_nonneg hpos.le hc₀.le)
    rw [mul_assoc, mul_inv_cancel₀ hc₀.ne', mul_one] at h
    linarith
  have h0 := hExp j hjK
  let e₁ := x / b.K
  let e₂ := x^3 / (b.K : ℝ)^2
  let e₃ := r * x^2 / b.K
  change |Real.log (b.W j / b.W 0) - b.ell * j + b.cStar * (j : ℝ)^2 / (2 * b.K)| ≤
    C₁ * (x / b.K + x^3 / (b.K : ℝ)^2 + r * (j : ℝ)^2 / b.K) at h0
  rw [hxsq] at h0
  change _ ≤ C₁ * (e₁ + e₂ + e₃) at h0
  have p₁ : 0 ≤ e₁ := by positivity
  have p₂ : 0 ≤ e₂ := by positivity
  have p₃ : 0 ≤ e₃ := by positivity
  have q₁ : e₁ ≤ 1 := (div_le_one hK₀).mpr (by linarith)
  have q₂ : e₂ ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc
      _ ≤ (b.P ^ (23/20 : ℝ))^3 := pow_le_pow_left₀ hx hj 3
      _ = b.P ^ (69/20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP₀.le]; norm_num
      _ ≤ b.P ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = _ := by rw [← hP₂]; norm_cast; ring
  have hrx : r * x ≤ 1 := by
    calc
      _ ≤ b.P ^ (-(3/2) : ℝ) * b.P ^ (23/20 : ℝ) := mul_le_mul hαβ hj hx (by positivity)
      _ = b.P ^ (-(7/20) : ℝ) := by rw [← Real.rpow_add hP₀]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
  have q₃ : e₃ ≤ 1 := by
    have : e₃ = r * x * e₁ := by dsimp only [e₃, e₁]; ring
    rw [this]
    exact mul_le_one₀ hrx p₁ q₁
  let u := b.cStar * x^2 / (2 * b.K)
  let y := b.ell * (j : ℝ)
  let ρ := Real.log (b.W j / b.W 0) - y + u
  have hu : 0 ≤ u := by
    have : 1 ≤ b.cStar := hStar.1
    positivity
  have hρ : |ρ| ≤ C₁ * (e₁ + e₂ + e₃) := h0
  have hρ' : |ρ| ≤ 3 * C₁ := by
    have := mul_le_mul_of_nonneg_left (show e₁ + e₂ + e₃ ≤ 3 by linarith) hC₁.le
    linarith
  have hy : |y| ≤ 2 * (r * x) := by
    dsimp only [y]
    rw [abs_mul, abs_of_nonneg hl₀]
    have := mul_le_mul_of_nonneg_right hlr hx
    linarith
  have hB : |y + ρ| ≤ B := (abs_add_le _ _).trans (by dsimp only [B]; linarith)
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hFeas j hj
  have hWj : 0 < b.W j := rank_weight_pos (rank_nonempty_of_bounds hm hKd f₁ f₂ f₃ f₄)
  have hWe : b.W j / b.W 0 = Real.exp (-u + y + ρ) := by
    rw [← Real.exp_log (div_pos hWj hW0)]
    congr 1
    dsimp only [ρ]; ring
  have hmain := exp_expansion hu hB
  rw [← hWe] at hmain
  have hexp : b.cStar * (j : ℝ)^2 / (2 * b.P^2) = u := by rw [hP₂, hxsq]
  rw [hexp]
  refine hmain.trans ?_
  have k₁ : (y + ρ)^2 ≤ 8 * (r^2 * x^2) + 6 * C₁^2 * (e₁ + e₂ + e₃) := by
    have := square_bound hy hρ hC₁.le hρ'
    rwa [mul_pow] at this
  have k₂ : |y| * u ≤ 6 * (r * x^3 / b.K) := by
    have t₁ : u ≤ 3 * (x^2 / b.K) := by
      have : u = b.cStar / 2 * (x^2 / b.K) := by dsimp only [u]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [show b.cStar ≤ 6 from hStar.2]) (by positivity)
    refine (mul_le_mul hy t₁ hu (by positivity)).trans (le_of_eq ?_)
    ring
  have hw : weightError b x = e₁ + e₂ + e₃ + r^2 * x^2 + r * x^3 / b.K := rfl
  exact assemble_errors hC₁.le (Real.exp_pos B).le (by positivity) (by positivity)
    (by positivity) hρ k₁ k₂ hw

end WindowShort
