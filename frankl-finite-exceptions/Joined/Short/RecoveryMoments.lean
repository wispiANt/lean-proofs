module

public import Joined.Short.Recovery

@[expose] public section

/-! Lemma 30.1(a) and (b). -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

variable {a : Parameters} {b : Split a} {q : PrecisionScore a.n} {D : Family a.n} {M L : ℕ}
  {Ω C c E : ℝ}

theorem scaled_variance {a : Parameters} {b : Split a} {q : PrecisionScore a.n}
    (h : ScoreFacts b q C) :
    2 / (a.r : ℝ) * ∑ x, (q.coeff x)^2 = 2 * q.scale^2 := by
  rw [h.scale_sq]; ring

/-- Moments of the central score on a scale `B ≥ S`. -/
theorem central_moment (h : RecoveryFacts b q D M L Ω C c E) (hf : Fractions b (2 / a.r))
    {B : ℝ} (hB : C ≤ B) (hS : q.scale ≤ B) (k : ℕ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => |centralScore q o / B| ^ k) ≤
      k.factorial * (2 * Real.exp 2) := by
  have hB₀ : 0 < B := by linarith [h.one_le]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hf
  have hs : |1 / B| * C ≤ 1 := by
    rw [abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hB₀, mul_one]; exact hB
  have hv : (1 / B)^2 * (2 / (a.r : ℝ) * ∑ x, (q.coeff x)^2) ≤ 2 := by
    rw [scaled_variance h.score, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ h.score.scale_nonneg hS 2
    linarith
  have h₁ := (central_mgf h.hm f₁ f₂ h.score f₃ f₄ hs).trans (Real.exp_le_exp.mpr hv)
  have h₂ := central_mgf h.hm f₁ f₂ h.score f₃ f₄ (s := -(1 / B)) (by rwa [abs_neg])
  rw [neg_sq] at h₂
  have h₂ := h₂.trans (Real.exp_le_exp.mpr hv)
  have hpt (o : ChainOrders b) : |centralScore q o / B| ^ k ≤ k.factorial *
      (Real.exp (1 / B * centralScore q o) + Real.exp (-(1 / B) * centralScore q o)) := by
    have hx := Real.pow_div_factorial_le_exp _ (abs_nonneg (centralScore q o / B)) k
    rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos)] at hx
    refine hx.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e₁ : 1 / B * centralScore q o = centralScore q o / B := by ring
    have e₂ : -(1 / B) * centralScore q o = -(centralScore q o / B) := by ring
    rw [e₁, e₂]
    rcases abs_cases (centralScore q o / B) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-(centralScore q o / B))]
    · linarith [Real.exp_pos (centralScore q o / B)]
  refine (expectation_mono _ fun o _ => hpt o).trans ?_
  rw [expectation_const_mul, expectation_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem power_shift {P Y : ℝ} (hP : 0 < P) (h : Y * P ^ (2/5 : ℝ) ≤ P ^ (4/5 : ℝ)) :
    Y * P ^ (-(4/5) : ℝ) ≤ P ^ (-(2/5) : ℝ) := by
  have := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hP.le (-(6/5)))
  rw [mul_assoc, ← Real.rpow_add hP, ← Real.rpow_add hP,
    show (2/5 : ℝ) + -(6/5) = -(4/5) by norm_num, show (4/5 : ℝ) + -(6/5) = -(2/5) by norm_num] at this
  exact this

theorem power_square {P : ℝ} (hP : 0 < P) :
    P ^ (1/10 : ℝ) * P ^ (1/10 : ℝ) = P * P ^ (-(4/5) : ℝ) := by
  nth_rw 3 [← Real.rpow_one P]
  rw [← Real.rpow_add hP, ← Real.rpow_add hP]; norm_num

/-- Outside the window `|x| ≤ P` the square is paid by the fourth power. -/
theorem sq_le_fourth {P : ℝ} (hP : 0 < P) (x : ℝ) :
    2 * x^2 ≤ 2 * P^2 + 2 / P^2 * |x|^4 := by
  have e4 : 2 / P^2 * |x|^4 = 2 * (x^2)^2 / P^2 := by
    rw [← sq_abs x]; ring
  rw [e4, ← sub_nonneg]
  have : 2 * P^2 + 2 * (x^2)^2 / P^2 - 2 * x^2 =
    2 * ((P^2 - x^2 / 2)^2 + 3/4 * (x^2)^2) / P^2 := by field_simp; ring
  rw [this]
  positivity

open Classical in
/-- The central score leaves the window `√(θ log P)` with probability at most `2 / P`. -/
theorem log_window_tail {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        if Real.sqrt (θ * Real.log b.P) < |centralScore (q i) o / b.P| then (1 : ℝ) else 0) ≤
        2 * b.P⁻¹ := by
  obtain ⟨C, c, E, hC, _, _, h⟩ := recovery_facts hs hCase hLoc hq
  have hPT := location_scale_tendsto hs hCase hLoc
  let H := 2 / θ
  have hH : 0 < H := by positivity
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hPT).bound
    (show 0 < 1 / ((H * C)^2 * θ) by positivity)
  filter_upwards [h 1 one_pos, location_fractions hs hCase hLoc,
    hq.2.1 (1 / (2 * H^2 * θ)) (by positivity), hlog, location_feasible hs hCase hLoc]
    with i h hFr hS hlog hFeas
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b 1) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  have hP₂ : b.P^2 = b.K := hFeas.2.2.2.1
  have hP := h.P_pos
  have hP₁ : 1 ≤ b.P := by linarith [h.P_large]
  have hl : 0 ≤ Real.log b.P := Real.log_nonneg hP₁
  let y := Real.sqrt (θ * Real.log b.P)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy₂ : y^2 = θ * Real.log b.P := Real.sq_sqrt (by positivity)
  have hlog' : Real.log b.P ≤ 1 / ((H * C)^2 * θ) * b.P := by
    have h' : ‖Real.log b.P‖ ≤ 1 / ((H * C)^2 * θ) * ‖b.P‖ := hlog
    rwa [Real.norm_of_nonneg hl, Real.norm_of_nonneg hP.le] at h'
  have hsC : H * y / b.P * C ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hP]
    refine abs_le_of_sq_le_sq' ?_ hP.le |>.2
    calc
      _ = (H * C)^2 * y^2 := by ring
      _ = (H * C)^2 * θ * Real.log b.P := by rw [hy₂]; ring
      _ ≤ (H * C)^2 * θ * (1 / ((H * C)^2 * θ) * b.P) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = b.P := by field_simp
      _ ≤ _ := by nlinarith
  have ht := central_tail h hFr.2.2.2 (s := H * y / b.P) (y := y * b.P) (by positivity) hsC
  have hS' : (q i).scale^2 ≤ 1 / (2 * H^2 * θ) * b.K := by
    rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hS
  have hexp : (H * y / b.P)^2 * (2 / ((s.params i).r : ℝ) * ∑ x, ((q i).coeff x)^2) -
      H * y / b.P * (y * b.P) ≤ -Real.log b.P := by
    rw [scaled_variance h.score]
    have e₁ : (H * y / b.P)^2 * (2 * (q i).scale^2) ≤ Real.log b.P := by
      calc
        _ ≤ (H * y / b.P)^2 * (2 * (1 / (2 * H^2 * θ) * b.K)) := by gcongr
        _ = y^2 / θ := by rw [← hP₂]; field_simp
        _ = _ := by rw [hy₂]; field_simp
    have e₂ : H * y / b.P * (y * b.P) = 2 * Real.log b.P := by
      calc
        _ = H * y^2 := by field_simp
        _ = _ := by rw [hy₂]; dsimp only [H]; field_simp
    linarith
  change expectation (univ : Finset (ChainOrders b)) (fun o =>
        if y < |centralScore (q i) o / b.P| then (1 : ℝ) else 0) ≤ 2 * b.P⁻¹
  have he : (fun o : ChainOrders b => if y < |centralScore (q i) o / b.P| then (1 : ℝ) else 0) =
      fun o => if y * b.P < |centralScore (q i) o| then (1 : ℝ) else 0 := by
    funext o
    simp only [abs_div, abs_of_pos hP, lt_div_iff₀ hP]
  rw [he]
  refine ht.trans ?_
  have := Real.exp_le_exp.mpr hexp
  rw [Real.exp_neg, Real.exp_log hP] at this
  linarith

set_option maxHeartbeats 600000 in
/-- **Lemma 30.1(b), second moment.** -/
theorem lemma_30_1_b {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/20) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        (cutoffError b (q i) (s.family i) Q δ o)^2) ≤ b.P ^ (-(2/5) : ℝ) := by
  classical
  obtain ⟨C, c, E, hC, hc, hE, h⟩ := recovery_facts hs hCase hLoc hq
  obtain ⟨H, hH, hw⟩ := lemma_30_1_c hs hCase hLoc hq 6 le_rfl
  have hPT := location_scale_tendsto hs hCase hLoc
  let θ : ℝ := 1/40
  let Y := Real.exp 9 * H + 32 + 4 * (24 * (2 * Real.exp 2))
  filter_upwards [h Q hQ, hw Q hQ δ hδ hδ', bad_negligible hs hCase hLoc hq hQ 4,
    log_window_tail hs hCase hLoc hq (show 0 < θ by norm_num [θ]),
    location_fractions hs hCase hLoc, location_budget_subpower hs hCase hLoc hq (1/10) (by norm_num),
    hq.2.1 1 one_pos, location_feasible hs hCase hLoc,
    eventually_power_gap hPT (show (2/5 : ℝ) < 4/5 by norm_num) Y,
    eventually_power_gap hPT (show (3/5 : ℝ) < 1 by norm_num) (2 / δ),
    hPT.eventually_ge_atTop (2 * (1 + C) / δ)]
    with i h hw hbad hlog hFr hB hS hFeas hY hsm₁ hsm₂
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  let bad : ChainOrders b → ℝ := fun o =>
    if Good b (q i) (clipM b Q) (clipL b) o then (0 : ℝ) else 1
  change expectation univ bad * b.P^4 ≤ 1 at hbad
  have hP := h.P_pos
  have hP₁ : 1 ≤ b.P := by linarith [h.P_large]
  have hP₂ : b.P^2 = b.K := hFeas.2.2.2.1
  change (q i).budget b ≤ b.P ^ (1/10 : ℝ) at hB
  change Y * b.P ^ (2/5 : ℝ) ≤ b.P ^ (4/5 : ℝ) at hY
  change 2 / δ * b.P ^ (3/5 : ℝ) ≤ b.P ^ (1 : ℝ) at hsm₁
  change 2 * (1 + C) / δ ≤ b.P at hsm₂
  rw [Real.rpow_one] at hsm₁
  have hsmall : b.P ^ (3/5 : ℝ) + 1 + C ≤ δ * b.P := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hsm₁
    rw [div_le_iff₀ hδ] at hsm₂
    linarith
  let y := Real.sqrt (θ * Real.log b.P)
  let out : ChainOrders b → ℝ := fun o =>
    if y < |centralScore (q i) o / b.P| then (1 : ℝ) else 0
  change expectation univ out ≤ 2 * b.P⁻¹ at hlog
  let e := cutoffError b (q i) (s.family i) Q δ
  let x : ChainOrders b → ℝ := fun o => centralScore (q i) o / b.P
  let w := centralWeight b (q i) 6
  change b.P * expectation univ (fun o => (e o)^2 * w o) ≤ H * (q i).budget b at hw
  have hl : 0 ≤ Real.log b.P := Real.log_nonneg hP₁
  have hy₂ : y^2 = θ * Real.log b.P := Real.sq_sqrt (by positivity)
  have hbad₀ (o) : 0 ≤ bad o := by dsimp only [bad]; split_ifs <;> norm_num
  have hout₀ (o) : 0 ≤ out o := by dsimp only [out]; split_ifs <;> norm_num
  have hwin (o : ChainOrders b) (hx : |x o| ≤ y) :
      1 ≤ Real.exp 9 * b.P ^ (1/10 : ℝ) * w o := by
    have hpow : b.P ^ (1/10 : ℝ) = Real.exp (4 * y^2) := by
      rw [Real.rpow_def_of_pos hP, hy₂]; congr 1; dsimp only [θ]; ring
    have hwo : w o = Real.exp (-(b.cStar * (x o)^2 / 2) - 6 * |x o|) := centralWeight_eq _ _ _ _
    rw [hwo]
    rw [hpow, ← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h₁ : (x o)^2 ≤ y^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h₂ := mul_le_mul_of_nonneg_right h.star.2 (sq_nonneg (x o))
    have h₃ : (x o)^2 = |x o|^2 := (sq_abs _).symm
    nlinarith [sq_nonneg (|x o| - 3)]
  have hpt (o : ChainOrders b) : (e o)^2 ≤
      Real.exp 9 * b.P ^ (1/10 : ℝ) * ((e o)^2 * w o) + out o + 4 * b.P^2 * bad o +
        2 / b.P^2 * |x o|^4 := by
    have hw₀ : 0 ≤ w o := (Real.exp_pos _).le
    have r₁ : 0 ≤ Real.exp 9 * b.P ^ (1/10 : ℝ) * ((e o)^2 * w o) := by positivity
    have r₂ : 0 ≤ 4 * b.P^2 * bad o := mul_nonneg (by positivity) (hbad₀ o)
    have r₃ : 0 ≤ 2 / b.P^2 * |x o|^4 := by positivity
    by_cases ho : Good b (q i) (clipM b Q) (clipL b) o
    · by_cases hx : |x o| ≤ y
      · have := mul_le_mul_of_nonneg_left (hwin o hx) (sq_nonneg (e o))
        have := hout₀ o
        nlinarith
      · have h₁ : out o = 1 := if_pos (not_le.mp hx)
        have h₂ := cutoffError_good h hQ hδ hδ' hsmall ho
        have h₃ : (e o)^2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (h₂.trans (by linarith))
        linarith
    · have hb : bad o = 1 := if_neg ho
      have h₁ := cutoffError_sq_le (δ := δ) h o
      change (e o)^2 ≤ 2 * (clipM b Q : ℝ)^2 / b.P^2 + 2 * (x o)^2 at h₁
      have hMP : 2 * (clipM b Q : ℝ)^2 / b.P^2 ≤ 2 * b.P^2 := by
        rw [div_le_iff₀ (by positivity)]
        have h₁ : (clipM b Q : ℝ) ≤ b.P^2 := h.clip_M.trans (by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num))
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
        nlinarith
      have h₂ : 2 * (x o)^2 ≤ 2 * b.P^2 + 2 / b.P^2 * |x o|^4 := sq_le_fourth hP _
      have := hout₀ o
      rw [hb]
      linarith
  have hm := central_moment h hFr.2.2.2 (B := b.P) (by linarith [h.large, Real.rpow_nonneg hP.le (3/5)])
    (by
      have hS' : (q i).scale^2 ≤ 1 * b.K := by
        rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hS
      rw [one_mul, ← hP₂] at hS'
      exact abs_le_of_sq_le_sq' hS' hP.le |>.2) 4
  change expectation univ (fun o => |x o|^4) ≤ _ at hm
  have h₁ := expectation_mono (univ : Finset (ChainOrders b)) (fun o _ => hpt o)
  rw [expectation_add, expectation_add, expectation_add, expectation_const_mul,
    expectation_const_mul, expectation_const_mul] at h₁
  change expectation univ (fun o => (e o)^2) ≤ b.P ^ (-(2/5) : ℝ)
  have hPs := power_square hP
  have hinv : b.P⁻¹ ≤ b.P ^ (-(4/5) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)
  have hinv₂ : 1 / b.P^2 ≤ b.P⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hP (by nlinarith)
  have k₁ : Real.exp 9 * b.P ^ (1/10 : ℝ) * expectation univ (fun o => (e o)^2 * w o) ≤
      Real.exp 9 * H * b.P ^ (-(4/5) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hP
    calc
      _ = Real.exp 9 * b.P ^ (1/10 : ℝ) * (b.P * expectation univ (fun o => (e o)^2 * w o)) := by
        ring
      _ ≤ Real.exp 9 * b.P ^ (1/10 : ℝ) * (H * b.P ^ (1/10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hB hH.le)) (by positivity)
      _ = Real.exp 9 * H * (b.P ^ (1/10 : ℝ) * b.P ^ (1/10 : ℝ)) := by ring
      _ = _ := by rw [hPs]; ring
  have k₂ : 4 * b.P^2 * expectation univ bad ≤ 4 * b.P ^ (-(4/5) : ℝ) := by
    have : 4 * b.P^2 * expectation univ bad = 4 * (expectation univ bad * b.P^4) * (1 / b.P^2) := by
      field_simp
    rw [this]
    calc
      _ ≤ 4 * 1 * (1 / b.P^2) := by gcongr
      _ ≤ _ := by linarith
  have k₃ : 2 / b.P^2 * expectation univ (fun o => |x o|^4) ≤
      4 * (24 * (2 * Real.exp 2)) * b.P ^ (-(4/5) : ℝ) := by
    have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf] at hm
    calc
      _ ≤ 2 / b.P^2 * (24 * (2 * Real.exp 2)) := by gcongr
      _ = 2 * (24 * (2 * Real.exp 2)) * (1 / b.P^2) := by ring
      _ ≤ 2 * (24 * (2 * Real.exp 2)) * b.P ^ (-(4/5) : ℝ) :=
        mul_le_mul_of_nonneg_left (hinv₂.trans hinv) (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [Real.exp_pos 2]
  have hfin := power_shift hP hY
  refine h₁.trans (le_trans ?_ hfin)
  have hp0 : 0 ≤ b.P ^ (-(4/5) : ℝ) := by positivity
  dsimp only [Y]
  linarith

end WindowShort
