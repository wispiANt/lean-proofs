module

public import Joined.Short.RecoveryClip

@[expose] public section

/-! Sizes used in the lower bound 30.2. -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

theorem prefix_mean_zero {n k : ℕ} (hk : k ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    (𝔼 e : Equiv.Perm (Fin n), score c (orderedPrefix e k)) = 0 := by
  rw [uniform_order_prefix hk (score c)]
  have h := LastTools.smean_linear (M := (univ : Finset (Fin n))) (k := k) (by simpa using hk) c
  rw [hc, mul_zero] at h
  exact h

theorem prefix_square {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {c : Fin n → ℝ}
    (hc : ∑ x, c x = 0) :
    (𝔼 e : Equiv.Perm (Fin n), (score c (orderedPrefix e k))^2) ≤
      (k : ℝ) / n * ∑ x, (c x)^2 := by
  rw [uniform_order_prefix hkn (fun X => (score c X)^2)]
  have h := centered_slice_second_moment (univ : Finset (Fin n)) c hk (by simpa using hkn) hc
  simp only [card_univ, Fintype.card_fin] at h
  have hcard : (0 : ℝ) < ((univ : Finset (Fin n)).powersetCard k).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hkn
  rw [expect_eq_sum_div_card]
  unfold slice score
  rw [div_le_iff₀ hcard]
  refine h.trans (le_of_eq (by ring))

variable {a : Parameters} {b : Split a}

/-- The second moment of the central score, with the larger sampling fraction. -/
theorem central_square (hm : b.m ≤ a.n) (hK₂ : 2 ≤ b.K) (hg₂ : 2 ≤ b.g) (hK : b.K ≤ b.m)
    (hg : b.g ≤ b.N) {q : PrecisionScore a.n} {C : ℝ} (hq : ScoreFacts b q C) {ρ : ℝ}
    (hρ₁ : (b.K : ℝ) / b.m ≤ ρ) (hρ₂ : (b.g : ℝ) / b.N ≤ ρ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => (centralScore q o)^2) ≤
      ρ * ∑ x, (q.coeff x)^2 := by
  have hI := hq.inside
  have hO := hq.outside
  rw [← sum_insideCoeff hm] at hI
  rw [← sum_outsideCoeff hm] at hO
  let U (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm q.coeff) (orderedPrefix e b.K)
  let V (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm q.coeff) (orderedPrefix e b.g)
  have hU₂ : (𝔼 e, (U e)^2) ≤ _ := prefix_square hK₂ hK hI
  have hV₂ : (𝔼 e, (V e)^2) ≤ _ := prefix_square hg₂ hg hO
  have hU : (𝔼 e, U e) = 0 := prefix_mean_zero hK hI
  have he : (fun o : ChainOrders b => (centralScore q o)^2) = fun o =>
      ((U o.1)^2 * 1 + 2 * (U o.1 * V o.2)) + 1 * (V o.2)^2 := by
    funext o
    have : centralScore q o = U o.1 + V o.2 := by
      unfold centralScore
      rw [chain_score hm]
      simp [U, V, score, insideCoeff, outsideCoeff]
    rw [this]; ring
  rw [he, expectation_add, expectation_add, expectation_const_mul,
    chain_expectation_mul (fun e => (U e)^2) (fun _ => 1), chain_expectation_mul U V,
    chain_expectation_mul (fun _ => 1) (fun e => (V e)^2), hU,
    expect_const univ_nonempty, expect_const univ_nonempty]
  have hs₁ : 0 ≤ ∑ x, (insideCoeff hm q.coeff x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs₂ : 0 ≤ ∑ x, (outsideCoeff hm q.coeff x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ x, (q.coeff x)^2 =
      ∑ x, (insideCoeff hm q.coeff x)^2 + ∑ x, (outsideCoeff hm q.coeff x)^2 := by
    have e₁ := sum_insideCoeff hm (fun x => (q.coeff x)^2)
    have e₂ := sum_outsideCoeff hm (fun x => (q.coeff x)^2)
    simp only [insideCoeff, outsideCoeff] at e₁ e₂ ⊢
    rw [e₁, e₂, add_comm, sum_sdiff (subset_univ _)]
  rw [hsum, mul_add]
  have k₁ := hU₂.trans (mul_le_mul_of_nonneg_right hρ₁ hs₁)
  have k₂ := hV₂.trans (mul_le_mul_of_nonneg_right hρ₂ hs₂)
  linarith

/-- The pair of rates enters 30.2 only through these bounds. -/
theorem slope_sizes {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      0 < b.α ∧ 0 < b.β ∧ b.β ≤ η ∧ 0 ≤ b.ell ∧ b.ell ≤ (1 + η) * (b.α + b.β) ∧
      (b.α + b.β) * (q i).scale^2 ≤ C * (q i).budget b ∧
      (b.α + b.β) * b.P ≤ η ∧
      |b.β - b.α| * (q i).scale^2 ≤ η * (q i).budget b := by
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  obtain ⟨C, hC, hRate⟩ := location_rate_bound hs hCase hLoc
  have hPT := location_scale_tendsto hs hCase hLoc
  have hfacts := (recovery_facts hs hCase hLoc hq)
  obtain ⟨C₂, c, E, _, _, _, hF⟩ := hfacts
  refine ⟨C, hC, fun η hη => ?_⟩
  have hEll := (log_odds_rate hs hLoc.1 hA).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))
  have hsm := hA.2.2.1.eventually (gt_mem_nhds hη)
  -- the difference of the rates, in the two cases of assumption (A)
  have hdiff : ∀ᶠ i in atTop, |(Split.pure (s.params i) (K i)).β -
      (Split.pure (s.params i) (K i)).α| * (q i).scale^2 ≤
      η * (q i).budget (Split.pure (s.params i) (K i)) := by
    rcases hA.2.2.2 with hratio | ⟨_, B, hB, hBig⟩
    · have hr := Metric.tendsto_nhds.mp hratio (η / C) (by positivity)
      filter_upwards [hr, hRate, hF 1 one_pos] with i hr hR hF
      let b := Split.pure (s.params i) (K i)
      obtain ⟨hα, hβ, _, _, hK⟩ := hR
      change 0 < b.α at hα
      change 0 < b.β at hβ
      change (b.K : ℝ) * (b.α + b.β) ≤ C * (s.params i).lam at hK
      have hP := hF.P_pos
      have hK₀ : (0 : ℝ) < b.K := Real.sqrt_pos.mp hP
      have h₁ : |b.β - b.α| ≤ η / C * (b.α + b.β) := by
        have h : |b.α / b.β - 1| < η / C := by simpa [Real.dist_eq] using hr
        rw [div_sub_one hβ.ne', abs_div, abs_of_pos hβ, div_lt_iff₀ hβ] at h
        rw [abs_sub_comm]
        have : 0 ≤ η / C * b.α := by positivity
        linarith
      have h₂ : (b.α + b.β) * (q i).scale^2 ≤ C * (q i).budget b := by
        have : b.α + b.β ≤ C * (s.params i).lam / b.K := by
          rw [le_div_iff₀ hK₀]; linarith
        refine (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans ?_
        unfold PrecisionScore.budget
        have : C * (s.params i).lam / b.K * (q i).scale^2 =
          C * ((s.params i).lam * (q i).scale^2 / b.K) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      calc
        _ ≤ η / C * (b.α + b.β) * (q i).scale^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
        _ = η / C * ((b.α + b.β) * (q i).scale^2) := by ring
        _ ≤ η / C * (C * (q i).budget b) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = η * (q i).budget b := by field_simp
    · filter_upwards [hBig, hRate, hF 1 one_pos, hq.2.1 (η / B) (by positivity)] with i hBig hR hF hS
      let b := Split.pure (s.params i) (K i)
      obtain ⟨hα, hβ, _, _, _⟩ := hR
      change 0 < b.α at hα
      change 0 < b.β at hβ
      change |b.α + b.β| ≤ B * |1 / (b.K : ℝ)| at hBig
      have hP := hF.P_pos
      have hK₀ : (0 : ℝ) < b.K := Real.sqrt_pos.mp hP
      rw [abs_of_pos (add_pos hα hβ), abs_of_pos (by positivity)] at hBig
      have hS' : (q i).scale^2 ≤ η / B * b.K := by
        rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hS
      have h₁ : |b.β - b.α| ≤ b.α + b.β := abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        _ ≤ B * (1 / b.K) * (η / B * b.K) :=
          mul_le_mul (h₁.trans hBig) hS' (sq_nonneg _) (by positivity)
        _ = η := by field_simp
        _ ≤ _ := le_mul_of_one_le_right hη.le hF.budget
  filter_upwards [hRate, hEll, hsm, hdiff, hF 1 one_pos,
    location_rank_lambda_subpower hs hCase hLoc (1/8) (by norm_num),
    eventually_power_gap hPT (show (1/4 : ℝ) < 1 by norm_num) (C / η),
    location_feasible hs hCase hLoc] with i hR hEll hsm hdiff hF hlam hgap hFeas
  let b := Split.pure (s.params i) (K i)
  obtain ⟨hα, hβ, hl, _, hK⟩ := hR
  change 0 < b.α at hα
  change 0 < b.β at hβ
  change (b.K : ℝ) * (b.α + b.β) ≤ C * (s.params i).lam at hK
  change b.α + b.β < η at hsm
  have hP := hF.P_pos
  have hP₂ : b.P^2 = b.K := hFeas.2.2.2.1
  have hK₀ : (0 : ℝ) < b.K := Real.sqrt_pos.mp hP
  refine ⟨hα, hβ, by change b.β ≤ η; linarith, hl,
    ((div_lt_iff₀ (add_pos hα hβ)).mp hEll).le, ?_, ?_, hdiff⟩
  · change (b.α + b.β) * (q i).scale^2 ≤ C * (q i).budget b
    have : b.α + b.β ≤ C * (s.params i).lam / b.K := by
      rw [le_div_iff₀ hK₀]; linarith
    refine (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans ?_
    unfold PrecisionScore.budget
    have : C * (s.params i).lam / b.K * (q i).scale^2 =
      C * ((s.params i).lam * (q i).scale^2 / b.K) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  · change (b.α + b.β) * b.P ≤ η
    have hlam' : (s.params i).lam ≤ b.P ^ (1/4 : ℝ) := by
      refine hlam.trans_eq ?_
      change (b.K : ℝ) ^ (1/8 : ℝ) = _
      rw [← hP₂, ← Real.rpow_natCast, ← Real.rpow_mul hP.le]
      norm_num
      rfl
    change C / η * b.P ^ (1/4 : ℝ) ≤ b.P ^ (1 : ℝ) at hgap
    rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hη] at hgap
    refine le_of_mul_le_mul_left ?_ hP
    have e : b.P * ((b.α + b.β) * b.P) = b.K * (b.α + b.β) := by rw [← hP₂]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hlam' hC.le
    linarith

end WindowShort
