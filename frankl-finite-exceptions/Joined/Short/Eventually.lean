module

public import Joined.Short.BadEvent

@[expose] public section

/-! The facts of §30 hold from some index on, and the bad event is negligible. -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

/-- The clip of §30: `L = ⌊P^(11/10)⌋`, `M = 10 Q L`. -/
noncomputable def clipL {a : Parameters} (b : Split a) : ℕ := ⌊b.P ^ (11/10 : ℝ)⌋₊
noncomputable def clipM {a : Parameters} (b : Split a) (Q : ℕ) : ℕ := 10 * Q * clipL b

theorem location_fractions {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      8 * b.K ≤ b.m ∧ 4 * b.g ≤ b.N ∧ 1/3 * (b.K : ℝ) ≤ b.g ∧
        Fractions b (2 / (s.params i).r) := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hβ := (hA.2.2.1).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hLoc.1, hA.2.1, hβ, pure_width_rates_pos hs hLoc.1,
    hs.2.1.eventually_ge_atTop 8] with i hi hg hβ hrates hr
  let b := Split.pure (s.params i) (K i)
  change 8 * b.K ≤ b.m ∧ 4 * b.g ≤ b.N ∧ 1/3 * (b.K : ℝ) ≤ b.g ∧ Fractions b (2 / (s.params i).r)
  change 1/3 * (b.K : ℝ) ≤ b.g at hg
  change b.α + b.β < 1 at hβ
  obtain ⟨hα₀, hβ₀⟩ : 0 < b.α ∧ 0 < b.β := hrates
  have hr' : (8 : ℝ) ≤ (s.params i).r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < (s.params i).r := by linarith
  have hm : b.m = (s.params i).t + (s.params i).r * b.K := by simp [b, Split.pure, width]
  have h8 : 8 * b.K ≤ b.m := by rw [hm]; nlinarith
  have hN₀ : (0 : ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hq : (b.g : ℝ) / b.N ≤ 2 / (s.params i).r := by
    rw [le_div_iff₀ hr₀, mul_comm]
    have : (s.params i).r * ((b.g : ℝ) / b.N) - 1 < 1 := by
      change b.β < 1
      linarith
    linarith
  have h4 : 4 * b.g ≤ b.N := by
    have h₁ : (b.g : ℝ) / b.N ≤ 1/4 := hq.trans ((div_le_iff₀ hr₀).mpr (by linarith))
    rw [div_le_iff₀ hN₀] at h₁
    have : (4 : ℝ) * b.g ≤ b.N := by linarith
    exact_mod_cast this
  refine ⟨h8, h4, hg, by omega, by omega, ?_, hq⟩
  rcases Nat.eq_zero_or_pos b.m with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  · have h0' : (0 : ℝ) < b.m := by exact_mod_cast h0
    rw [div_le_div_iff₀ h0' hr₀]
    have h1 : ((s.params i).r * b.K : ℝ) ≤ b.m := by
      rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (s.params i).t]
    linarith

/-- One power of `P` beats a constant multiple of a smaller one. -/
theorem eventually_power_gap {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {x y : ℝ} (hxy : x < y)
    (k : ℝ) : ∀ᶠ i in atTop, k * P i ^ x ≤ P i ^ y := by
  have h := ((tendsto_rpow_atTop (show 0 < y - x by linarith)).comp hP).eventually_ge_atTop k
  filter_upwards [h, hP.eventually_gt_atTop 0] with i hi hP₀
  have h₁ := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hP₀.le x)
  refine h₁.trans (le_of_eq ?_)
  change P i ^ (y - x) * P i ^ x = _
  rw [← Real.rpow_add hP₀]
  congr 1
  ring

/-- **The setting of §30 from some index on.** The constants do not depend
on the length parameter `Q`. -/
theorem recovery_facts {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q) :
    ∃ C c E : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < E ∧ ∀ Q : ℕ, 0 < Q → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E := by
  obtain ⟨C, hC, hFacts⟩ := precision_scoreFacts hq
  obtain ⟨E, hE, hErr⟩ := hq.2.2.1 1 one_pos
  obtain ⟨c, hc, hAt⟩ := location_atoms_sharp hs hCase hLoc
  have hPT := location_scale_tendsto hs hCase hLoc
  refine ⟨C, c, E, hC, hc, hE, fun Q hQ => ?_⟩
  filter_upwards [hFacts, hErr, hAt, location_feasible hs hCase hLoc,
    location_cStar_bounds hs hCase hLoc, location_fractions hs hCase hLoc,
    eventually_power_gap hPT (show (23/20 : ℝ) < 2 by norm_num) 20,
    eventually_power_gap hPT (show (3/5 : ℝ) < 1 by norm_num) 200,
    eventually_power_gap hPT (show (1 : ℝ) < 11/10 by norm_num) 11,
    eventually_power_gap hPT (show (11/10 : ℝ) < 23/20 by norm_num) (10 * Q + 8),
    hPT.eventually_ge_atTop (200 * (C + 3)), (Sequence.width_tendsto hs).eventually_ge_atTop 0]
    with i hF hErr hAt hFeas hStar hFr g₁ g₂ g₃ g₄ hPC hW₀
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E
  obtain ⟨hm, hKd, hP, hP₂, _, _, hFeas⟩ := hFeas
  change 1 ≤ b.P at hP
  change b.P^2 = b.K at hP₂
  change 200 * (C + 3) ≤ b.P at hPC
  change 20 * b.P ^ (23/20 : ℝ) ≤ b.P ^ (2 : ℝ) at g₁
  change 200 * b.P ^ (3/5 : ℝ) ≤ b.P ^ (1 : ℝ) at g₂
  change 11 * b.P ^ (1 : ℝ) ≤ b.P ^ (11/10 : ℝ) at g₃
  change (10 * Q + 8) * b.P ^ (11/10 : ℝ) ≤ b.P ^ (23/20 : ℝ) at g₄
  rw [Real.rpow_one] at g₂ g₃
  have hP₀ : 0 < b.P := by linarith
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hP₂] at g₁
  have hL₁ : (clipL b : ℝ) ≤ b.P ^ (11/10 : ℝ) := Nat.floor_le (by positivity)
  have hL₂ : b.P ^ (11/10 : ℝ) < clipL b + 1 := Nat.lt_floor_add_one _
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hP11 : 0 ≤ b.P ^ (11/10 : ℝ) := by positivity
  obtain ⟨h8, h4, hg3, _⟩ := hFr
  change 8 * b.K ≤ b.m at h8
  change 4 * b.g ≤ b.N at h4
  change 1/3 * (b.K : ℝ) ≤ b.g at hg3
  have hlam₀ : 0 ≤ (s.params i).lam := by
    have hv := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1)
    have hEq : (s.params i).W * (s.params i).ϑ = (s.params i).lam := div_mul_cancel₀ _ hv.2.1.ne'
    rw [← hEq]
    exact mul_nonneg hW₀ hv.2.1.le
  refine ⟨hm, hKd, hF, hC, hc, hE, (hs.1 i).2.2.2.2.1, hFeas, hAt, ?_, ?_, ?_, hStar, hErr,
    budget_ge_one b (q i) hlam₀, ?_, ?_, ?_⟩
  · intro W hW
    have h23 : 11 ≤ b.P ^ (23/20 : ℝ) := by
      have : (8 : ℝ) * b.P ^ (11/10 : ℝ) ≤ (10 * Q + 8) * b.P ^ (11/10 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hP11
        linarith
      linarith
    have k₁ : (6 * (W + 2) : ℝ) ≤ b.K := by linarith
    have k₂ : ((W + 2 : ℕ) : ℝ) ≤ b.g := by push_cast; linarith
    have k₁' : 6 * (W + 2) ≤ b.K := by exact_mod_cast k₁
    have k₂' : W + 2 ≤ b.g := by exact_mod_cast k₂
    refine ⟨by omega, by omega, by omega, ?_⟩
    omega
  · have : (clipM b Q : ℝ) = 10 * Q * clipL b := by simp [clipM]
    rw [this]
    calc
      _ ≤ 10 * Q * b.P ^ (11/10 : ℝ) := mul_le_mul_of_nonneg_left hL₁ (by positivity)
      _ ≤ (10 * Q + 8) * b.P ^ (11/10 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hP11
      _ ≤ _ := g₄
  · unfold clipM
    exact Nat.le_mul_of_pos_left _ (by omega)
  · linarith
  · linarith
  · have : (1 + 8) * b.P ^ (11/10 : ℝ) ≤ (10 * Q + 8) * b.P ^ (11/10 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP11
    linarith

/-- Powers of `P` lose against `exp (-P^(1/20))`. -/
theorem power_exp_small {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (k : ℕ) (H : ℝ) :
    ∀ᶠ i in atTop, H * P i ^ k * Real.exp (-(P i ^ (1/20 : ℝ))) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (20 * k)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/20 by norm_num)).comp hP)
  have h' := (h.const_mul H).eventually (gt_mem_nhds (show H * 0 < 1 by simp))
  filter_upwards [h', hP.eventually_gt_atTop 0] with i hi hP₀
  refine le_trans (le_of_eq ?_) hi.le
  change H * P i ^ k * _ = H * ((P i ^ (1/20 : ℝ)) ^ (20 * k) * Real.exp (-(P i ^ (1/20 : ℝ))))
  rw [← mul_assoc]
  congr 2
  rw [← Real.rpow_natCast (P i ^ (1/20 : ℝ)), ← Real.rpow_mul hP₀.le, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

open Classical in
/-- The bad event is negligible. -/
theorem bad_negligible {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    {Q : ℕ} (hQ : 0 < Q) (k : ℕ) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b))
        (fun o => if Good b (q i) (clipM b Q) (clipL b) o then (0 : ℝ) else 1) * b.P ^ k ≤ 1 := by
  obtain ⟨C, c, E, hC, _, _, h⟩ := recovery_facts hs hCase hLoc hq
  have hPT := location_scale_tendsto hs hCase hLoc
  let V := 20 * Q * C^2
  filter_upwards [h Q hQ, location_fractions hs hCase hLoc, hq.2.1 1 one_pos,
    power_exp_small hPT (k + 2) (6 * Real.exp V + 2 * Real.exp 2),
    eventually_power_gap hPT (show (0 : ℝ) < 11/20 by norm_num) C,
    eventually_power_gap hPT (show (1/20 : ℝ) < 1/10 by norm_num) 8,
    location_feasible hs hCase hLoc, hs.2.1.eventually_ge_atTop 1]
    with i h hFr hS hExp gC g₂ hFeas hr
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  have hP₂ : b.P^2 = b.K := hFeas.2.2.2.1
  have hP₀ := h.P_pos
  have hP := h.P_large
  let Z := expectation (univ : Finset (ChainOrders b))
        (fun o => if Good b (q i) (clipM b Q) (clipL b) o then (0 : ℝ) else 1)
  change Z * b.P ^ k ≤ 1
  let y := b.P ^ (1/20 : ℝ)
  change (6 * Real.exp V + 2 * Real.exp 2) * b.P ^ (k + 2) * Real.exp (-y) ≤ 1 at hExp
  change C * b.P ^ (0 : ℝ) ≤ b.P ^ (11/20 : ℝ) at gC
  change 8 * b.P ^ (1/20 : ℝ) ≤ b.P ^ (1/10 : ℝ) at g₂
  rw [Real.rpow_zero, mul_one] at gC
  have hbad := bad_probability h hFr.2.2.2 (s := b.P ^ (-(11/20) : ℝ)) (s' := 1 / b.P)
    (by positivity) (by
      rw [Real.rpow_neg hP₀.le, inv_mul_le_iff₀ (by positivity), mul_one]; exact gC)
    (by positivity) (by
      rw [one_div, inv_mul_le_iff₀ hP₀, mul_one]
      linarith [h.large, h.one_le, Real.rpow_nonneg hP₀.le (3/5)])
  change Z ≤ _ at hbad
  have hL₁ : (clipL b : ℝ) ≤ b.P ^ (11/10 : ℝ) := Nat.floor_le (by positivity)
  have hL₂ : b.P ^ (11/10 : ℝ) < clipL b + 1 := Nat.lt_floor_add_one _
  have hM : (clipM b Q : ℝ) = 10 * Q * clipL b := by simp [clipM]
  have e₁ : (b.P ^ (-(11/20) : ℝ))^2 * (2 * (clipM b Q) * C^2) ≤ V := by
    have e : (b.P ^ (-(11/20) : ℝ))^2 * b.P ^ (11/10 : ℝ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP₀.le, ← Real.rpow_add hP₀]; norm_num
    rw [hM]
    calc
      _ ≤ (b.P ^ (-(11/20) : ℝ))^2 * (2 * (10 * Q * b.P ^ (11/10 : ℝ)) * C^2) := by gcongr
      _ = V * ((b.P ^ (-(11/20) : ℝ))^2 * b.P ^ (11/10 : ℝ)) := by dsimp only [V]; ring
      _ = V := by rw [e, mul_one]
  have e₂ : b.P ^ (-(11/20) : ℝ) * b.P ^ (3/5 : ℝ) = y := by
    rw [← Real.rpow_add hP₀]; norm_num [y]
  have e₃ : (1 / b.P)^2 * (2 / ((s.params i).r : ℝ) * ∑ x, ((q i).coeff x)^2) ≤ 2 := by
    have hr₀ : (0 : ℝ) < (s.params i).r := by exact_mod_cast hr
    have hS' : (q i).scale^2 ≤ b.K := by
      have := hS
      rw [one_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at this
      exact this
    have e : 2 / ((s.params i).r : ℝ) * ∑ x, ((q i).coeff x)^2 = 2 * (q i).scale^2 := by
      rw [h.score.scale_sq]; ring
    rw [e, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), hP₂]
    linarith
  have e₄ : y ≤ 1 / b.P * ((clipL b : ℝ) / 4) := by
    have hs11 : b.P ^ (11/10 : ℝ) = b.P * b.P ^ (1/10 : ℝ) := by
      nth_rw 2 [← Real.rpow_one b.P]
      rw [← Real.rpow_add hP₀]; norm_num
    have hy₁ : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hP₀]
    have h₁ := mul_le_mul_of_nonneg_left g₂ hP₀.le
    rw [← hs11] at h₁
    change b.P * (8 * y) ≤ _ at h₁
    have h₂ : 1 ≤ y * b.P := one_le_mul_of_one_le_of_one_le hy₁ (by linarith)
    linarith
  have hM' : (2 * (clipM b Q : ℝ) + 1) ≤ 3 * b.P^2 := by
    have h₁ := h.clip_M
    have h₂ : b.P ^ (23/20 : ℝ) ≤ b.P^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h₃ : 1 ≤ b.P^2 := one_le_pow₀ (by linarith)
    linarith
  have f₁ : Real.exp ((b.P ^ (-(11/20) : ℝ))^2 * (2 * (clipM b Q) * C^2) -
      b.P ^ (-(11/20) : ℝ) * b.P ^ (3/5 : ℝ)) ≤ Real.exp V * Real.exp (-y) := by
    rw [← Real.exp_add, e₂]
    exact Real.exp_le_exp.mpr (by linarith)
  have f₂ : Real.exp ((1 / b.P)^2 * (2 / ((s.params i).r : ℝ) * ∑ x, ((q i).coeff x)^2) -
      1 / b.P * ((clipL b : ℝ) / 4)) ≤ Real.exp 2 * Real.exp (-y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hZ : Z ≤ (6 * Real.exp V + 2 * Real.exp 2) * b.P^2 * Real.exp (-y) := by
    have h₁ : (2 * (clipM b Q : ℝ) + 1) * (2 * Real.exp ((b.P ^ (-(11/20) : ℝ))^2 *
        (2 * (clipM b Q) * C^2) - b.P ^ (-(11/20) : ℝ) * b.P ^ (3/5 : ℝ))) ≤
        3 * b.P^2 * (2 * (Real.exp V * Real.exp (-y))) := by gcongr
    have h₂ : 1 ≤ b.P^2 := one_le_pow₀ (by linarith)
    have h₃ : 2 * (Real.exp 2 * Real.exp (-y)) ≤ 2 * (Real.exp 2 * Real.exp (-y)) * b.P^2 :=
      le_mul_of_one_le_right (by positivity) h₂
    linarith
  calc
    _ ≤ (6 * Real.exp V + 2 * Real.exp 2) * b.P^2 * Real.exp (-y) * b.P^k :=
      mul_le_mul_of_nonneg_right hZ (by positivity)
    _ = (6 * Real.exp V + 2 * Real.exp 2) * b.P^(k + 2) * Real.exp (-y) := by ring
    _ ≤ 1 := hExp

end WindowShort
