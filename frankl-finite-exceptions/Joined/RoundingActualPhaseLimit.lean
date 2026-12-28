module

public import Joined.PairRoundingLinearPhaseExact
public import Joined.PairRoundingPhaseTransfer
public import Joined.RoundingCoupledPhaseLimit
public import Joined.RoundingEventAnd
public import Joined.RoundingSequenceExperiment
public import Joined.RoundingTraversalLimit

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

open Classical in
set_option maxHeartbeats 900000 in
/-- The coupled cutoff law has the required central phase limit
once its central linear energy is bounded and the absolute noise
error at the larger sampled cutoff is small. -/
theorem rounding_actual_phase_limit (D : PairCutoffSequence) (c₁ : ℝ)
    (hc₁ : 0 < c₁) (hD : D.Valid c₁) (F : RoundingFieldSequence D) (S R : ℕ → ℝ)
    (hV : F.Valid S R)
    (hSR : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hSmall : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P))
    (hBound : ∀ᶠ i in atTop, ∀ o u, |((D.tests i).cutoff o u : ℝ)| ≤ R i)
    (hStop : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (D.tests i).average (fun o u =>
        let t := (D.tests i).cutoff o u
        if ε < |(t : ℝ) - F.value i ((chainOfOrders o).row t)| then 1 else 0))
        atTop (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B)
    (hMoment : ∀ᶠ i in atTop, ∑ x, roundingSequenceWeight D S i x*
      (roundingSequenceCentralChange D i x)^2 ≤ B)
    (hNoise : ∀ ε : ℝ, 0 < ε → Tendsto (fun i =>
      ∑ x, if ε < |roundingSequenceNoiseError F i x| then roundingSequenceWeight D S i x else 0)
        atTop (𝓝 0)) :
    Tendsto (pairRoundingMeanPhase D S) atTop (𝓝 1) := by
  classical
  let b i := Split.pure (D.s.params i) (D.K i)
  let f := D.tests
  let w := roundingSequenceWeight D S
  let T := roundingSequenceCutoff D false
  let U := roundingSequenceCutoff D true
  let P := roundingSequenceField F false
  let Q := roundingSequenceField F true
  let Z := roundingSequenceCentralChange D
  let p i := 1/(((4 : ℕ) : ℝ)*S i^2)
  have hp : ∀ᶠ i in atTop, p i ∈ Set.Icc 0 1 := by
    filter_upwards [hSR] with i hi
    have hS : 1 ≤ S i^2 := by nlinarith only [hi.1,sq_nonneg (S i-1)]
    unfold p
    exact ⟨by positivity,(div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩
  have hw : ∀ᶠ i in atTop, ∀ x, 0 ≤ w i x := by
    filter_upwards [hp,hD.2.2.2.2] with i hpi hfi
    exact pair_rounding_weight_nonneg (f i) hfi _ hpi
  have hMass : ∀ᶠ i in atTop, ∑ x, w i x = 1 := by
    filter_upwards [hp,hD.2.2.2.2] with i hpi hfi
    exact pair_rounding_outcome_mass (f i) hfi _ hpi
  have hFail (x η v : ℝ) : (if x ≤ η then 0 else v) = (if η < x then v else 0) := by
    by_cases hx : x ≤ η
    · rw [if_pos hx,if_neg (not_lt_of_ge hx)]
    · rw [if_neg hx,if_pos (lt_of_not_ge hx)]
  have hStop' (noisy : Bool) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i => ∑ x,
        if |(roundingSequenceCutoff D noisy i x : ℝ)-
          roundingSequenceField F noisy i x (roundingSequenceCutoff D noisy i x)| ≤ ε
        then 0 else w i x) atTop (𝓝 0) := by
    apply (hStop ε hε).congr'
    filter_upwards [hp] with i hpi
    let J (o : ChainOrders (b i)) (u : Fin (f i).count) :=
      let t := (f i).cutoff o u
      if ε < |(t : ℝ)-F.value i ((chainOfOrders o).row t)| then (1 : ℝ) else 0
    change (f i).average J = _
    rw [← pair_rounding_outcome_marginal (f i) (p i) hpi J noisy]
    apply sum_congr rfl
    intro x _
    let t := roundingSequenceCutoff D noisy i x
    let z := |(t : ℝ)-roundingSequenceField F noisy i x t|
    change w i x*(if ε < z then 1 else 0) = if z ≤ ε then 0 else w i x
    by_cases hz : ε < z
    · rw [if_pos hz,if_neg (not_le_of_gt hz),mul_one]
    · rw [if_neg hz,if_pos (le_of_not_gt hz),mul_zero]
  have hGood (η : ℝ) (hη : 0 < η) :
      Tendsto (fun i => ∑ x, if
        |(T i x : ℝ)-P i x (T i x)| ≤ η ∧
        |(U i x : ℝ)-Q i x (U i x)| ≤ η ∧
        |P i x (T i x)-P i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |Q i x (U i x)-Q i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |Q i x (max (T i x) (U i x))-P i x (max (T i x) (U i x))-Z i x| ≤ η
        then 0 else w i x) atTop (𝓝 0) := by
    let Ω i := RoundingSequenceOutcome D i
    let P₀ (i : ℕ) (x : Ω i) := |(T i x : ℝ)-P i x (T i x)| ≤ η
    let P₁ (i : ℕ) (x : Ω i) := |(U i x : ℝ)-Q i x (U i x)| ≤ η
    let P₂ (i : ℕ) (x : Ω i) :=
      |P i x (T i x)-P i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|)
    let P₃ (i : ℕ) (x : Ω i) :=
      |Q i x (U i x)-Q i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|)
    let P₄ (i : ℕ) (x : Ω i) :=
      |Q i x (max (T i x) (U i x))-P i x (max (T i x) (U i x))-Z i x| ≤ η
    have h₂ : Tendsto (fun i => ∑ x, if P₂ i x then 0 else w i x) atTop (𝓝 0) := by
      have H := rounding_actual_traversal_limit D c₁ hc₁ hD F S R hV hSR hSmall hBound false η hη
      exact H.congr (fun i => sum_congr rfl (fun x _ => (hFail _ _ _).symm))
    have h₃ : Tendsto (fun i => ∑ x, if P₃ i x then 0 else w i x) atTop (𝓝 0) := by
      have H := rounding_actual_traversal_limit D c₁ hc₁ hD F S R hV hSR hSmall hBound true η hη
      exact H.congr (fun i => sum_congr rfl (fun x _ => (hFail _ _ _).symm))
    have h₄ : Tendsto (fun i => ∑ x, if P₄ i x then 0 else w i x) atTop (𝓝 0) := by
      exact (hNoise η hη).congr (fun i => sum_congr rfl (fun x _ => (hFail _ _ _).symm))
    let P₃₄ (i : ℕ) (x : Ω i) := P₃ i x ∧ P₄ i x
    let P₂₄ (i : ℕ) (x : Ω i) := P₂ i x ∧ P₃₄ i x
    let P₁₄ (i : ℕ) (x : Ω i) := P₁ i x ∧ P₂₄ i x
    have h₃₄ := finite_rounding_event_and w P₃ P₄ hw h₃ h₄
    have h₂₄ := finite_rounding_event_and w P₂ P₃₄ hw h₂ h₃₄
    have h₁₄ := finite_rounding_event_and w P₁ P₂₄ hw (hStop' true η hη) h₂₄
    have hAll := finite_rounding_event_and w P₀ P₁₄ hw (hStop' false η hη) h₁₄
    exact hAll.congr (fun i => sum_congr rfl (fun x _ => by
      by_cases hx : P₀ i x ∧ P₁₄ i x
      · have hx' := hx
        dsimp only [P₀,P₁₄,P₂₄,P₃₄,P₁,P₂,P₃,P₄] at hx'
        simp only [ite_eq_left hx,ite_eq_left hx']
      · have hx' := hx
        dsimp only [P₀,P₁₄,P₂₄,P₃₄,P₁,P₂,P₃,P₄] at hx'
        simp only [ite_eq_right hx,ite_eq_right hx']))
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp (hw.and hMass)
  let a (i : ℕ) := i+i₀
  have ha : Tendsto a atTop atTop := tendsto_add_atTop_nat i₀
  have hAll (i : ℕ) := hi₀ (a i) (Nat.le_add_left ..)
  have H := rounding_coupled_phase_limit (fun i => w (a i)) (fun i => Z (a i))
    (fun i => T (a i)) (fun i => U (a i)) (fun i => P (a i)) (fun i => Q (a i))
    (fun i => (hAll i).1) (fun i => (hAll i).2) B hB (ha.eventually hMoment)
    (fun η hη => (hGood η hη).comp ha)
  let φ (i : ℕ) : ℂ := ∑ x : RoundingSequenceOutcome D i, (w i x : ℂ)*roundingPhase (Z i x)
  have H₁ : Tendsto (fun i => φ (i+i₀)) atTop (𝓝 1) := H
  have H' : Tendsto φ atTop (𝓝 1) := (tendsto_add_atTop_iff_nat i₀).mp H₁
  apply H'.congr'
  filter_upwards [pair_window_room D c₁ hc₁ hD 1,hD.2.2.2.2] with i hi hfi
  obtain ⟨hm,_,_,hK,hG,_,_⟩ := hi
  change 9*(b i).K ≤ (b i).m at hK
  have hk : (b i).K ≤ (b i).m := by omega
  change 9*(b i).g ≤ (b i).N at hG
  have hg : (b i).g ≤ (b i).N := by omega
  rw [pairRoundingMeanPhase,dif_pos hm]
  exact pair_rounding_linear_phase_exact (f i) hfi hm hk hg (D.coeff i) (S i)

end WindowRanks
