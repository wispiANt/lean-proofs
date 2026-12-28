module

public import Joined.Short.Residual
public import Joined.Window.DiffuseConclusion

@[expose] public section

/-! Facts (i) and (iii) of §29: the rates and the Gaussian profile of the
rank weights at a location width. -/

open Finset Filter Window WindowRanks
open scoped Topology

namespace WindowShort

/-- Every fixed power gap absorbs a constant on the scale `P`. -/
theorem location_scale_tendsto {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i => (Split.pure (s.params i) (K i)).P) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl).1)

/-- The window `|j| ≤ P^(23/20)` consists of feasible ranks. -/
theorem location_feasible {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.m ≤ (s.params i).n ∧ b.K ≤ (s.params i).d ∧ 1 ≤ b.P ∧ b.P ^ 2 = b.K ∧
      3 * b.P ^ (23/20 : ℝ) ≤ b.K ∧ b.P ^ (23/20 : ℝ) ≤ b.g ∧
      ∀ j : ℤ, |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) → Feasible b j := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hPT := location_scale_tendsto hs hCase hLoc
  have hPow := ((tendsto_rpow_atTop (show (0 : ℝ) < 17/20 by norm_num)).comp hPT).eventually_ge_atTop 3
  have hβ := (hA.2.2.1).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hLoc.1, hA.2.1, hPT.eventually_ge_atTop 1, hPow, hβ,
    pure_width_rates_pos hs hLoc.1, hs.2.1.eventually_ge_atTop 4] with i hi hg hP hPow hβ hrates hr
  let b := Split.pure (s.params i) (K i)
  change b.m ≤ (s.params i).n ∧ b.K ≤ (s.params i).d ∧ 1 ≤ b.P ∧ b.P ^ 2 = b.K ∧
      3 * b.P ^ (23/20 : ℝ) ≤ b.K ∧ b.P ^ (23/20 : ℝ) ≤ b.g ∧
      ∀ j : ℤ, |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) → Feasible b j
  change 1 ≤ b.P at hP
  change 3 ≤ b.P ^ (17/20 : ℝ) at hPow
  change 1/3 * (b.K : ℝ) ≤ b.g at hg
  change b.α + b.β < 1 at hβ
  obtain ⟨hα₀, hβ₀⟩ : 0 < b.α ∧ 0 < b.β := hrates
  have hP₀ : 0 < b.P := zero_lt_one.trans_le hP
  have hP₂ : b.P ^ 2 = (b.K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsplit : b.P ^ (23/20 : ℝ) * b.P ^ (17/20 : ℝ) = b.K := by
    rw [← Real.rpow_add hP₀, ← hP₂, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < b.P ^ (23/20 : ℝ) := Real.rpow_pos_of_pos hP₀ _
  have h3 : 3 * b.P ^ (23/20 : ℝ) ≤ b.K := by
    rw [← hsplit]
    nlinarith
  have hgw : b.P ^ (23/20 : ℝ) ≤ b.g := by linarith
  refine ⟨hi.2.le, hi.1, hP, hP₂, h3, hgw, fun j hj => ?_⟩
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  have hr' : (4 : ℝ) ≤ (s.params i).r := by exact_mod_cast hr
  have hm : (4 : ℝ) * b.K ≤ b.m := by
    have h : (b.m : ℝ) = (s.params i).t + (s.params i).r * b.K := by simp [b, Split.pure, width]
    rw [h]
    nlinarith [Nat.cast_nonneg (α := ℝ) (s.params i).t, Nat.cast_nonneg (α := ℝ) b.K]
  have hN₀ : (0 : ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hN : (2 : ℝ) * b.g ≤ b.N := by
    have h : (s.params i).r * ((b.g : ℝ) / b.N) < 2 := by
      have : (s.params i).r * ((b.g : ℝ) / b.N) - 1 < 1 := by
        change b.β < 1
        linarith
      linarith
    rw [← mul_div_assoc, div_lt_iff₀ hN₀] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) b.g]
  have hKn : (0 : ℝ) ≤ b.K := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) ≤ b.K + j by linarith)
  · exact_mod_cast (show (b.K : ℝ) + j ≤ b.m by linarith)
  · exact_mod_cast (show (0 : ℝ) ≤ b.g - j by linarith)
  · exact_mod_cast (show (b.g : ℝ) - j ≤ b.N by linarith)

/-- Fact (i): the rates are of order `lambda / K`. -/
theorem location_rate_bound {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      0 < b.α ∧ 0 < b.β ∧ 0 ≤ b.ell ∧ b.ell ≤ 2 * (b.α + b.β) ∧
      (b.K : ℝ) * (b.α + b.β) ≤ C * (s.params i).lam := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  obtain ⟨_, C, _, hC, hComp⟩ := location_rank_comparison hs hCase hLoc
  have hEll := (log_odds_rate hs hLoc.1 hA).eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [hComp, hEll, pure_width_rates_pos hs hLoc.1, (central_scale hs hLoc.1 hA).2]
    with i hComp hEll hrates hSc
  let b := Split.pure (s.params i) (K i)
  obtain ⟨hα₀, hβ₀⟩ : 0 < b.α ∧ 0 < b.β := hrates
  refine ⟨hα₀, hβ₀, hSc.2.1, ((div_lt_iff₀ (add_pos hα₀ hβ₀)).mp hEll).le, ?_⟩
  have hϑ := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
  have hEq : (s.params i).W * (s.params i).ϑ = (s.params i).lam := div_mul_cancel₀ _ hϑ.ne'
  obtain ⟨_, hKW, _, _, hAu, _, hBu⟩ := hComp
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hAu hBu) (Nat.cast_nonneg (α := ℝ) (K i))
  have h₂ := mul_le_mul_of_nonneg_right hKW (mul_nonneg hC.le hϑ.le)
  change (K i : ℝ) * (b.α + b.β) ≤ _
  calc
    _ ≤ (K i : ℝ) * (C * (s.params i).ϑ + C * (s.params i).ϑ) := h₁
    _ = 2 * ((K i : ℝ) * (C * (s.params i).ϑ)) := by ring
    _ ≤ 2 * (2 * (s.params i).W * (C * (s.params i).ϑ)) := by linarith
    _ = 4 * C * ((s.params i).W * (s.params i).ϑ) := by ring
    _ = _ := by rw [hEq]

/-- The slope of the rank weights is smaller than `P^(-3/2)`. -/
theorem location_slope_small {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      0 ≤ b.ell ∧ b.ell ≤ b.P ^ (-(3/2) : ℝ) ∧ 0 < b.α ∧ 0 < b.β ∧
        b.α + b.β ≤ b.P ^ (-(3/2) : ℝ) := by
  obtain ⟨C, hC, hRate⟩ := location_rate_bound hs hCase hLoc
  have hPT := location_scale_tendsto hs hCase hLoc
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hPT).eventually_ge_atTop
    (2 * C)
  filter_upwards [hRate, hBig, hPT.eventually_ge_atTop 1,
    location_rank_lambda_subpower hs hCase hLoc (1/8) (by norm_num)] with i hRate hBig hP hLam
  let b := Split.pure (s.params i) (K i)
  change 2 * C ≤ b.P ^ (1/4 : ℝ) at hBig
  change 1 ≤ b.P at hP
  have hP₀ : 0 < b.P := zero_lt_one.trans_le hP
  have hP₂ : b.P ^ 2 = (b.K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨hα, hβ, hl, hl', hK⟩ := hRate
  have hLam' : (s.params i).lam ≤ b.P ^ (1/4 : ℝ) := by
    refine hLam.trans_eq ?_
    change (b.K : ℝ) ^ (1/8 : ℝ) = _
    rw [← hP₂, ← Real.rpow_natCast, ← Real.rpow_mul hP₀.le]
    norm_num
  have hmain : 2 * (b.α + b.β) ≤ b.P ^ (-(3/2) : ℝ) := by
    have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
    apply le_of_mul_le_mul_left _ hK₀
    have hR : (b.K : ℝ) * b.P ^ (-(3/2) : ℝ) = b.P ^ (1/4 : ℝ) * b.P ^ (1/4 : ℝ) := by
      rw [← hP₂, ← Real.rpow_natCast, ← Real.rpow_add hP₀, ← Real.rpow_add hP₀]
      norm_num
    rw [hR]
    have h1 := mul_le_mul_of_nonneg_left hLam' (show 0 ≤ 2 * C by positivity)
    have h2 := mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hP₀.le (1/4))
    calc
      _ = 2 * ((b.K : ℝ) * (b.α + b.β)) := by ring
      _ ≤ 2 * (C * (s.params i).lam) := by
        have h := hK
        change (b.K : ℝ) * (b.α + b.β) ≤ _ at h
        linarith
      _ ≤ _ := by linarith
  refine ⟨hl, (show b.ell ≤ 2 * (b.α + b.β) from hl').trans hmain, hα, hβ, ?_⟩
  change b.α + b.β ≤ _
  have : 0 < b.α := hα
  have : 0 < b.β := hβ
  linarith

/-- The second-order coefficient is between one and six. -/
theorem location_cStar_bounds {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      1 ≤ b.cStar ∧ b.cStar ≤ 6 := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  filter_upwards [hA.2.1, hA.1.eventually_ge_atTop 1, hs.2.1.eventually_ge_atTop 3] with i hg hK hr
  let b := Split.pure (s.params i) (K i)
  change 1 ≤ (1 + (b.K : ℝ) / b.g) / (1 - 1 / ((s.params i).r : ℝ)) ∧
    (1 + (b.K : ℝ) / b.g) / (1 - 1 / ((s.params i).r : ℝ)) ≤ 6
  change 1/3 * (b.K : ℝ) ≤ b.g at hg
  have hK' : (1 : ℝ) ≤ b.K := by exact_mod_cast hK
  have hr' : (3 : ℝ) ≤ (s.params i).r := by exact_mod_cast hr
  have hg₀ : (0 : ℝ) < b.g := by linarith
  have hq : (b.K : ℝ) / b.g ≤ 3 := (div_le_iff₀ hg₀).mpr (by linarith)
  have hq₀ : 0 ≤ (b.K : ℝ) / b.g := by positivity
  have hi : 1 / ((s.params i).r : ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hr'
  have hi₀ : 0 ≤ 1 / ((s.params i).r : ℝ) := by positivity
  have hd : 0 < 1 - 1 / ((s.params i).r : ℝ) := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

/-- **Fact (iii).** Gaussian lower bound for the rank weights on the window
`|j| ≤ P^(23/20)`, with the exact exponent. -/
theorem location_atoms_sharp {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ j : ℤ,
      let b := Split.pure (s.params i) (K i)
      |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) →
        c * Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) / b.P ≤ b.W j := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  obtain ⟨c₀, C₁, hc₀, hC₁, hExp⟩ := rank_ratios.2.2 (1/3) (by norm_num)
  have hExp := (hExp s K hs hLoc.1 hA).1
  obtain ⟨c, hc, hLow⟩ := location_atoms_lower hs hCase hLoc
  have hPT := location_scale_tendsto hs hCase hLoc
  have hWin := ((tendsto_rpow_atTop (show (0 : ℝ) < 17/20 by norm_num)).comp hPT).eventually_ge_atTop
    c₀⁻¹
  refine ⟨c * Real.exp (-(1 + 3 * C₁)), by positivity, ?_⟩
  filter_upwards [hExp, hLow, hWin, location_feasible hs hCase hLoc,
    location_slope_small hs hCase hLoc] with i hExp hLow hWin hFeas hSlope j
  let b := Split.pure (s.params i) (K i)
  change |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) →
    c * Real.exp (-(1 + 3 * C₁)) * Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) / b.P ≤ b.W j
  intro hj
  obtain ⟨hm, hKd, hP, hP₂, h3, _, hFeas⟩ := hFeas
  change b.m ≤ (s.params i).n at hm
  change b.K ≤ (s.params i).d at hKd
  change 1 ≤ b.P at hP
  change b.P ^ 2 = b.K at hP₂
  change c₀⁻¹ ≤ b.P ^ (17/20 : ℝ) at hWin
  obtain ⟨hl₀, hl, hα, hβ, hαβ⟩ := hSlope
  change b.ell ≤ b.P ^ (-(3/2) : ℝ) at hl
  change b.α + b.β ≤ b.P ^ (-(3/2) : ℝ) at hαβ
  have hP₀ : 0 < b.P := zero_lt_one.trans_le hP
  have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
  let x := |(j : ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hxsq : (j : ℝ)^2 = x^2 := (sq_abs _).symm
  have hsplit : b.P ^ (23/20 : ℝ) * b.P ^ (17/20 : ℝ) = b.K := by
    rw [← Real.rpow_add hP₀, ← hP₂, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < b.P ^ (23/20 : ℝ) := Real.rpow_pos_of_pos hP₀ _
  have hjK : |(j : ℝ)| ≤ c₀ * (K i : ℝ) := by
    refine hj.trans ?_
    change _ ≤ c₀ * (b.K : ℝ)
    rw [← hsplit]
    have h := mul_le_mul_of_nonneg_left hWin (mul_nonneg hpos.le hc₀.le)
    rw [mul_assoc, mul_inv_cancel₀ hc₀.ne', mul_one] at h
    linarith
  have h0 := hExp j hjK
  change |Real.log (b.W j / b.W 0) - b.ell * j + b.cStar * (j : ℝ)^2 / (2 * b.K)| ≤
    C₁ * (x / b.K + x^3 / (b.K : ℝ)^2 + (b.α + b.β) * (j : ℝ)^2 / b.K) at h0
  have e₁ : x / b.K ≤ 1 := (div_le_one hK₀).mpr (by linarith)
  have e₂ : x^3 / (b.K : ℝ)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc
      _ ≤ (b.P ^ (23/20 : ℝ))^3 := pow_le_pow_left₀ hx hj 3
      _ = b.P ^ (69/20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP₀.le]; norm_num
      _ ≤ b.P ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = _ := by rw [← hP₂]; norm_cast; ring
  have hsmall : b.P ^ (-(3/2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
  have e₃ : (b.α + b.β) * (j : ℝ)^2 / b.K ≤ 1 := by
    rw [div_le_one hK₀, hxsq]
    calc
      _ ≤ b.P ^ (-(3/2) : ℝ) * (b.P ^ (23/20 : ℝ))^2 :=
        mul_le_mul hαβ (pow_le_pow_left₀ hx hj 2) (by positivity) (by positivity)
      _ = b.P ^ (4/5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP₀.le, ← Real.rpow_add hP₀]; norm_num
      _ ≤ b.P ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = _ := by rw [← hP₂]; norm_cast
  have e₄ : |b.ell * j| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hl₀]
    calc
      _ ≤ b.P ^ (-(3/2) : ℝ) * b.P ^ (23/20 : ℝ) := mul_le_mul hl hj hx (by positivity)
      _ = b.P ^ (-(7/20) : ℝ) := by rw [← Real.rpow_add hP₀]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
  have hlog : -(1 + 3 * C₁) - b.cStar * (j : ℝ)^2 / (2 * b.K) ≤ Real.log (b.W j / b.W 0) := by
    have h₁ := (abs_le.mp h0).1
    have h₂ := (abs_le.mp e₄).1
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e₁ e₂) e₃) hC₁.le
    linarith
  have hW0 : c / b.P ≤ b.W 0 := by
    have h := hLow 0
    refine h ?_
    simpa using hP₀.le
  have hW0' : 0 < b.W 0 := (div_pos hc hP₀).trans_le hW0
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hFeas j hj
  have hWj : 0 < b.W j := rank_weight_pos (rank_nonempty_of_bounds hm hKd f₁ f₂ f₃ f₄)
  have hexp := (Real.le_log_iff_exp_le (div_pos hWj hW0')).mp hlog
  have hfin := (le_div_iff₀ hW0').mp hexp
  refine le_trans ?_ hfin
  have hE : Real.exp (-(1 + 3 * C₁) - b.cStar * (j : ℝ)^2 / (2 * b.K)) =
      Real.exp (-(1 + 3 * C₁)) * Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) := by
    rw [← Real.exp_add, hP₂]
    congr 1
  rw [hE]
  calc
    _ = Real.exp (-(1 + 3 * C₁)) * Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) * (c / b.P) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW0 (by positivity)

/-- The form of fact (iii) with an absolute constant in the exponent. -/
theorem location_atoms_gaussian {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ j : ℤ,
      let b := Split.pure (s.params i) (K i)
      |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) →
        c * Real.exp (-(3 * (j : ℝ)^2 / b.P^2)) / b.P ≤ b.W j := by
  obtain ⟨c, hc, h⟩ := location_atoms_sharp hs hCase hLoc
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, location_cStar_bounds hs hCase hLoc, location_feasible hs hCase hLoc]
    with i h hStar hFeas j
  let b := Split.pure (s.params i) (K i)
  change |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) → c * Real.exp (-(3 * (j : ℝ)^2 / b.P^2)) / b.P ≤ b.W j
  intro hj
  refine le_trans ?_ (h j hj)
  have hP : 0 ≤ b.P := Real.sqrt_nonneg _
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le) hP
  have h6 : b.cStar ≤ 6 := hStar.2
  have hq : b.cStar * (j : ℝ)^2 / (2 * b.P^2) = b.cStar / 2 * ((j : ℝ)^2 / b.P^2) := by
    rw [mul_div_mul_comm]
  have hq' : 3 * (j : ℝ)^2 / b.P^2 = 3 * ((j : ℝ)^2 / b.P^2) := mul_div_assoc _ _ _
  change -(3 * (j : ℝ)^2 / b.P^2) ≤ -(b.cStar * (j : ℝ)^2 / (2 * b.P^2))
  rw [hq, hq']
  have := mul_le_mul_of_nonneg_right (show b.cStar / 2 ≤ 3 by linarith)
    (show 0 ≤ (j : ℝ)^2 / b.P^2 by positivity)
  linarith

end WindowShort
