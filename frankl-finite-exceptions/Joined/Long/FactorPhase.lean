module

public import Joined.Long.FactorLimits
public import Joined.PairRoundingLinearPhaseExact
public import Joined.RoundingCoupledPhaseLimit
public import Joined.RoundingEventAnd

@[expose] public section

/-! The central phase of an experiment whose cutoffs are recovered by a sum of fields with
external factors. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

namespace CutoffExperiment
variable (D : CutoffExperiment) (S : ℕ → ℝ)

abbrev Outcome (i : ℕ) := PairRoundingOutcome (D.b i) (D.tests i).count

noncomputable def outcomeWeight (i : ℕ) (x : D.Outcome i) : ℝ :=
  pairRoundingOutcomeWeight (D.tests i) (1/(((4 : ℕ) : ℝ)*S i^2)) x

noncomputable def order (noisy : Bool) (i : ℕ) (x : D.Outcome i) : ChainOrders (D.b i) :=
  if noisy then pairRoundingRelabel x.1 x.2.2.1 else x.1

noncomputable def stop (noisy : Bool) (i : ℕ) (x : D.Outcome i) : ℤ :=
  (D.tests i).cutoff (D.order noisy i x) x.2.2.2

noncomputable def centralChange (i : ℕ) (x : D.Outcome i) : ℝ :=
  score (D.coeff i) ((chainOfOrders (D.order true i x)).row 0) -
    score (D.coeff i) ((chainOfOrders (D.order false i x)).row 0)

/-- The function `F` agrees with `τ` of the cutoff at the first stop, in probability. -/
def Recovers (τ : ℕ → ℤ → ℝ) (F : (i : ℕ) → Row (D.a i).n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (D.tests i).average (fun o u =>
    let t := (D.tests i).cutoff o u
    if ε < |τ i t - F i ((chainOfOrders o).row t)| then 1 else 0)) atTop (𝓝 0)

end CutoffExperiment

/-- The increments of `τ` are those of the identity up to a factor `1 + e`. -/
def NearIdentity (τ : ℤ → ℝ) (R e : ℝ) : Prop :=
  ∀ s t : ℤ, |(s:ℝ)| ≤ R → |(t:ℝ)| ≤ R → |τ s - τ t - ((s - t : ℤ) : ℝ)| ≤ e * |((s - t : ℤ) : ℝ)|

/-- Passing from `τ` of the stop to the stop itself. -/
theorem normalize_event {τ : ℤ → ℝ} {R e η z : ℝ} {T U : ℤ} {P Q : ℤ → ℝ} (hη : 0 < η)
    (h : NearIdentity τ R e) (he : e ≤ η/2) (hT : |(T : ℝ)| ≤ R) (hU : |(U : ℝ)| ≤ R)
    (H : |τ T - P T| ≤ η/2 ∧ |τ U - Q U| ≤ η/2 ∧
      |P T - P (max T U)| ≤ η/2 * (1 + |((U - T : ℤ) : ℝ)|) ∧
      |Q U - Q (max T U)| ≤ η/2 * (1 + |((U - T : ℤ) : ℝ)|) ∧
      |Q (max T U) - P (max T U) - z| ≤ η/2) :
    |(T : ℝ) - (P T - (τ T - T))| ≤ η ∧ |(U : ℝ) - (Q U - (τ U - U))| ≤ η ∧
      |(P T - (τ T - T)) - (P (max T U) - (τ (max T U) - ((max T U : ℤ) : ℝ)))| ≤
        η * (1 + |((U - T : ℤ) : ℝ)|) ∧
      |(Q U - (τ U - U)) - (Q (max T U) - (τ (max T U) - ((max T U : ℤ) : ℝ)))| ≤
        η * (1 + |((U - T : ℤ) : ℝ)|) ∧
      |(Q (max T U) - (τ (max T U) - ((max T U : ℤ) : ℝ))) -
        (P (max T U) - (τ (max T U) - ((max T U : ℤ) : ℝ))) - z| ≤ η := by
  have h0 : 0 ≤ |((U - T : ℤ) : ℝ)| := abs_nonneg _
  have hX : |((max T U : ℤ) : ℝ)| ≤ R := by
    rcases max_choice T U with hc | hc <;> rw [hc] <;> assumption
  have hdiff (s : ℤ) (hs : |(s:ℝ)| ≤ R) (hs' : |((s - max T U : ℤ) : ℝ)| ≤ |((U - T : ℤ) : ℝ)|) :
      |(τ s - s) - (τ (max T U) - ((max T U : ℤ) : ℝ))| ≤ η/2 * |((U - T : ℤ) : ℝ)| := by
    have h1 := h s _ hs hX
    rw [show (τ s - s) - (τ (max T U) - ((max T U : ℤ) : ℝ)) =
      τ s - τ (max T U) - ((s - max T U : ℤ) : ℝ) by push_cast; ring]
    exact h1.trans ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs' (by linarith)))
  have hd1 := hdiff T hT (by
    rcases le_total T U with hc | hc
    · rw [max_eq_right hc, ← Int.cast_abs, ← Int.cast_abs, abs_sub_comm]
    · rw [max_eq_left hc, sub_self]; simp)
  have hd2 := hdiff U hU (by
    rcases le_total T U with hc | hc
    · rw [max_eq_right hc, sub_self]; simp
    · rw [max_eq_left hc])
  obtain ⟨a1, a2, a3, a4, a5⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (T : ℝ) - (P T - (τ T - T)) = τ T - P T by ring]; linarith
  · rw [show (U : ℝ) - (Q U - (τ U - U)) = τ U - Q U by ring]; linarith
  · rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add a3 hd1).trans ?_)
    nlinarith only [h0, hη]
  · rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add a4 hd2).trans ?_)
    nlinarith only [h0, hη]
  · rw [sub_sub_sub_cancel_right]; linarith

/-- The conditions of the extended form of 24.4 (§33.5). The fields recover `τ` of the first
stop. Only its increments matter, because the two stops differ by a tight amount. -/
structure FactorRecovery (D : CutoffExperiment) (F : (i : ℕ) → FactorFields (D.a i))
    (τ : ℕ → ℤ → ℝ) (C κ c₁ : ℝ) (S R e : ℕ → ℝ) : Prop where
  valid : D.Valid c₁
  rates : Rates S R fun i => ((D.b i).K : ℝ)
  good : ∀ᶠ i in atTop, (F i).Good (D.b i) C κ (S i) (R i)
  bounded : ∀ᶠ i in atTop, ∀ o u, |((D.tests i).cutoff o u : ℝ)| ≤ R i / 2
  coeff_le : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C
  energy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2
  error : Tendsto e atTop (𝓝 0)
  central : ∀ᶠ i in atTop, ∀ ν, (F i).centralError (D.b i) (D.coeff i) ν ≤ e i * (S i)^2
  slope : ∀ᶠ i in atTop, ∀ t, |∑ ν, (F i).weight ν * ((F i).factor ν 0 t * (F i).slope ν) - 1| ≤ e i
  near : ∀ᶠ i in atTop, NearIdentity (τ i) (R i / 2) (e i)
  recovers : D.Recovers τ fun i => (F i).value (D.b i) (D.coeff i) (D.b i).P

section
variable {D : CutoffExperiment} {F : (i : ℕ) → FactorFields (D.a i)} {τ : ℕ → ℤ → ℝ}
  {C κ c₁ : ℝ} {S R e : ℕ → ℝ}

theorem cut_floor {T : ℤ} {R : ℝ} (h : |(T : ℝ)| ≤ R) : |T| ≤ (⌊R⌋₊ : ℤ) := by
  have h0 : 0 ≤ R := (abs_nonneg _).trans h
  have h1 : ((T.natAbs : ℕ) : ℝ) ≤ R := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have h2 := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]; exact_mod_cast h2

theorem cut_floor_half {T : ℤ} {R : ℝ} (h : |(T : ℝ)| ≤ R / 2) : |T| ≤ (⌊R⌋₊ : ℤ) := by
  have := (abs_nonneg _).trans h
  exact cut_floor (h.trans (by linarith))

theorem noise_mem {S : ℝ} (hS : 1 ≤ S) : 1/(((4 : ℕ) : ℝ)*S^2) ∈ Set.Icc (0:ℝ) 1 := by
  have h : 1 ≤ S^2 := by nlinarith only [hS]
  exact ⟨by positivity, (div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩

theorem FactorRecovery.weight_nonneg (h : FactorRecovery D F τ C κ c₁ S R e) :
    ∀ᶠ i in atTop, ∀ x, 0 ≤ D.outcomeWeight S i x := by
  filter_upwards [h.valid.valid, h.rates.one_le] with i hv hS
  exact pair_rounding_weight_nonneg _ hv _ (noise_mem hS.1)

open Classical in
theorem FactorRecovery.traversal (h : FactorRecovery D F τ C κ c₁ S R e) (hC : 1 ≤ C)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (noisy : Bool) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i => ∑ x : D.Outcome i,
      if δ * (1 + |((D.stop true i x - D.stop false i x : ℤ) : ℝ)|) <
        |(F i).value (D.b i) (D.coeff i) (D.b i).P
            ((chainOfOrders (D.order noisy i x)).row (D.stop noisy i x)) -
          (F i).value (D.b i) (D.coeff i) (D.b i).P
            ((chainOfOrders (D.order noisy i x)).row (max (D.stop false i x) (D.stop true i x)))|
      then D.outcomeWeight S i x else 0) atTop (𝓝 0) := by
  revert δ
  let d i := driftBudget C κ c₁ (S i) (R i) (D.b i).K (Real.sqrt (D.b i).K)
  let q i := squareBudget C κ c₁ (S i) (R i) (D.b i).K (Real.sqrt (D.b i).K)
  have hd : Tendsto d atTop (𝓝 0) := h.rates.driftBudget_tendsto C κ c₁
  have hq : Tendsto q atTop (𝓝 0) := h.rates.squareBudget_tendsto C κ c₁
  refine rounding_dyadic_probability_limit _ ?_ ?_ 4 (by norm_num)
    (fun η i => (d i/η)^2 + (q i/η)^2) ?_ ?_
  · intro δ _
    filter_upwards [h.weight_nonneg] with i hw
    exact sum_nonneg fun x _ => by split_ifs <;> first | exact hw x | exact le_rfl
  · intro δ ε _ hδε
    filter_upwards [h.weight_nonneg] with i hw
    refine sum_le_sum fun x _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ((mul_le_mul_of_nonneg_right hδε (by positivity)).trans_lt h1) h2
    · exact hw x
    · exact le_rfl
  · intro η _
    simpa only [zero_div, zero_pow two_ne_zero, add_zero] using
      ((hd.div_const η).pow 2).add ((hq.div_const η).pow 2)
  · intro η hη
    filter_upwards [h.valid.boxRoom hc₁ hκ h.rates, h.valid.valid, h.good, h.coeff_le, h.bounded,
      h.rates.one_le] with i hb hv hg hco hbd hS
    have hK : (0:ℝ) < (D.b i).K := by exact_mod_cast hb.K_pos
    have := factor_traversal (D.tests i) hv hb hκ hc₁ (Real.sqrt_pos.mpr hK) (by linarith)
      (by linarith [hS.1]) (F i) hg (D.coeff i) hco (fun o u => cut_floor_half (hbd o u))
      _ (noise_mem hS.1) noisy η hη
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun x _ => ?_
    cases noisy <;> rfl

theorem FactorRecovery.moment (h : FactorRecovery D F τ C κ c₁ S R e) (hC : 1 ≤ C)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) :
    ∀ᶠ i in atTop, ∑ x, D.outcomeWeight S i x * (D.centralChange i x)^2 ≤ 40000 * C := by
  filter_upwards [h.valid.boxRoom hc₁ hκ h.rates, h.valid.valid, h.energy, h.valid.rate,
    h.rates.one_le] with i hb hv hen hr hS
  exact score_noise (D.tests i) hv hb (by linarith) hS.1 (D.coeff i) hen hr.1.2 hr.2.2
    (fun _ _ _ => 0) (fun _ _ _ => by simp)

theorem FactorRecovery.noise (h : FactorRecovery D F τ C κ c₁ S R e) (hC : 1 ≤ C)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => ∑ x : D.Outcome i,
      if ε < |(F i).value (D.b i) (D.coeff i) (D.b i).P
            ((chainOfOrders (D.order true i x)).row (max (D.stop false i x) (D.stop true i x))) -
          (F i).value (D.b i) (D.coeff i) (D.b i).P
            ((chainOfOrders (D.order false i x)).row (max (D.stop false i x) (D.stop true i x))) -
          D.centralChange i x|
      then D.outcomeWeight S i x else 0) atTop (𝓝 0) := by
  have hlim := (h.rates.noiseBudget_tendsto C κ c₁ h.error).div_const ε
  rw [zero_div] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [h.weight_nonneg] with i hw
    exact sum_nonneg fun x _ => by split_ifs <;> first | exact hw x | exact le_rfl
  · filter_upwards [h.valid.boxRoom hc₁ hκ h.rates, h.valid.valid, h.good, h.coeff_le, h.bounded,
      h.rates.one_le, h.energy, h.valid.rate, h.valid.centered, h.central, h.weight_nonneg,
      h.slope] with i hb hv hg hco hbd hS hen hr hcen hce hw hsl
    have hK : (0:ℝ) < (D.b i).K := by exact_mod_cast hb.K_pos
    have hmain := factor_noise (D.tests i) hv hb hκ hc₁ (Real.sqrt_pos.mpr hK) hC hS.1 hS.2 (F i) hg
      (D.coeff i) hco hcen hen hr.1.2 hr.2.2 (fun o u => cut_floor_half (hbd o u)) (ε := e i) hce hsl
    rw [le_div_iff₀ hε, sum_mul]
    refine le_trans (sum_le_sum fun x _ => ?_) hmain
    change _ ≤ D.outcomeWeight S i x * _
    split_ifs with h1
    · exact mul_le_mul_of_nonneg_left h1.le (hw x)
    · rw [zero_mul]; exact mul_nonneg (hw x) (abs_nonneg _)

open Classical in
/-- The central linear phase tends to one. -/
theorem FactorRecovery.phase (h : FactorRecovery D F τ C κ c₁ S R e) (hC : 1 ≤ C)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) :
    Tendsto (fun i => ∑ x, (D.outcomeWeight S i x : ℂ) * roundingPhase (D.centralChange i x))
      atTop (𝓝 1) := by
  let w := D.outcomeWeight S
  let T := D.stop false
  let U := D.stop true
  let Z := D.centralChange
  let P₀ (i : ℕ) (x : D.Outcome i) (j : ℤ) :=
    (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders (D.order false i x)).row j)
  let Q₀ (i : ℕ) (x : D.Outcome i) (j : ℤ) :=
    (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders (D.order true i x)).row j)
  -- the normalized functions recover the stop itself
  let P (i : ℕ) (x : D.Outcome i) (j : ℤ) := P₀ i x j - (τ i j - j)
  let Q (i : ℕ) (x : D.Outcome i) (j : ℤ) := Q₀ i x j - (τ i j - j)
  have hw := h.weight_nonneg
  have hMass : ∀ᶠ i in atTop, ∑ x, w i x = 1 := by
    filter_upwards [h.valid.valid, h.rates.one_le] with i hv hS
    exact pair_rounding_outcome_mass (D.tests i) hv _ (noise_mem hS.1)
  have hFail (x η v : ℝ) : (if x ≤ η then 0 else v) = (if η < x then v else 0) := by
    by_cases hx : x ≤ η
    · rw [ite_eq_left hx, ite_eq_right (not_lt_of_ge hx)]
    · rw [ite_eq_right hx, ite_eq_left (lt_of_not_ge hx)]
  have hStop (noisy : Bool) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i => ∑ x : D.Outcome i,
        if |τ i (D.stop noisy i x) - (F i).value (D.b i) (D.coeff i) (D.b i).P
          ((chainOfOrders (D.order noisy i x)).row (D.stop noisy i x))| ≤ ε
        then 0 else w i x) atTop (𝓝 0) := by
    refine (h.recovers ε hε).congr' ?_
    filter_upwards [h.rates.one_le] with i hS
    rw [← pair_rounding_outcome_marginal (D.tests i) _ (noise_mem hS.1) _ noisy]
    refine sum_congr rfl fun x _ => ?_
    rw [hFail]
    change _ * (if ε < |τ i (D.stop noisy i x) - _| then (1:ℝ) else 0) = _
    rw [mul_ite, mul_one, mul_zero]
    rfl
  have hRaw (η : ℝ) (hη : 0 < η) :
      Tendsto (fun i => ∑ x, if
        |τ i (T i x)-P₀ i x (T i x)| ≤ η ∧
        |τ i (U i x)-Q₀ i x (U i x)| ≤ η ∧
        |P₀ i x (T i x)-P₀ i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |Q₀ i x (U i x)-Q₀ i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |Q₀ i x (max (T i x) (U i x))-P₀ i x (max (T i x) (U i x))-Z i x| ≤ η
        then 0 else w i x) atTop (𝓝 0) := by
    have h₂ := (h.traversal hC hκ hc₁ false η hη).congr
      (fun i => sum_congr rfl fun x _ => (hFail _ _ _).symm)
    have h₃ := (h.traversal hC hκ hc₁ true η hη).congr
      (fun i => sum_congr rfl fun x _ => (hFail _ _ _).symm)
    have h₄ := (h.noise hC hκ hc₁ η hη).congr
      (fun i => sum_congr rfl fun x _ => (hFail _ _ _).symm)
    have h₃₄ := finite_rounding_event_and w _ _ hw h₃ h₄
    have h₂₄ := finite_rounding_event_and w _ _ hw h₂ h₃₄
    have h₁₄ := finite_rounding_event_and w _ _ hw (hStop true η hη) h₂₄
    have hAll := finite_rounding_event_and w _ _ hw (hStop false η hη) h₁₄
    convert hAll
  have hGood (η : ℝ) (hη : 0 < η) :
      Tendsto (fun i => ∑ x, if
        |(T i x : ℝ)-P i x (T i x)| ≤ η ∧
        |(U i x : ℝ)-Q i x (U i x)| ≤ η ∧
        |P i x (T i x)-P i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |Q i x (U i x)-Q i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |Q i x (max (T i x) (U i x))-P i x (max (T i x) (U i x))-Z i x| ≤ η
        then 0 else w i x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hRaw (η/2) (by linarith))
    · filter_upwards [hw] with i hw
      exact sum_nonneg fun x _ => by split_ifs <;> first | exact hw x | exact le_rfl
    · filter_upwards [hw, h.near, h.bounded, h.error.eventually (gt_mem_nhds
        (show (0:ℝ) < η/2 by linarith))] with i hw hnear hbd he
      refine sum_le_sum fun x _ => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact hw x
      · exact absurd (normalize_event hη hnear he.le (hbd _ _) (hbd _ _) h2) h1
      · exact le_rfl
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp (hw.and hMass)
  let a (i : ℕ) := i+i₀
  have ha : Tendsto a atTop atTop := tendsto_add_atTop_nat i₀
  have hAll (i : ℕ) := hi₀ (a i) (Nat.le_add_left ..)
  have H := rounding_coupled_phase_limit (fun i => w (a i)) (fun i => Z (a i))
    (fun i => T (a i)) (fun i => U (a i)) (fun i => P (a i)) (fun i => Q (a i))
    (fun i => (hAll i).1) (fun i => (hAll i).2) (40000 * C) (by linarith)
    (ha.eventually (h.moment hC hκ hc₁)) (fun η hη => (hGood η hη).comp ha)
  exact (tendsto_add_atTop_iff_nat i₀).mp H

end

end WindowLong
