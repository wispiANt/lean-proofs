module

public import Joined.Location.ConcretePairingUniform
public import Joined.Location.StagePaymentSum
public import Joined.Location.StageSamplingRate

@[expose] public section

namespace Window.Location

open Finset Filter LastTools Asymptotics
open scoped Topology

private theorem nominal_pairing_bound {L : ℕ} (v w : Fin L → ℝ) (r T C B : ℝ)
    (_hr : 0 < r) (hC : 0 < C) (hB : 0 ≤ B)
    (hv : ∑ x,v x = 0) (hV : ∑ x,v x^2 = r)
    (hW : r*(∑ x,(w x-T/L)^2) ≤ C*B^2) :
    |∑ x,v x*w x| ≤ (C+1)*B := by
  have h := centered_pairing_square_bound v w (T/L) hv
  rw [hV] at h
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) hB)).1
  rw [sq_abs,mul_pow]
  have hC' : C ≤ (C+1)^2 := by nlinarith only [sq_nonneg C,hC]
  exact h.trans (hW.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)))

private theorem payment_stage_bound {A a B C e δ q : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B) (he : 0 < e) (hδ : 0 < δ)
    (hδ₀ : δ ≤ 1) (hδ₁ : δ ≤ e/(6*(C+1)))
    (hq : 0 ≤ q) (hq' : |q-1| ≤ δ) (ha : |a-A| ≤ δ*B)
    (hA : |A| ≤ (C+1)*B) :
    A-e*B ≤ q*a := by
  have hScale : 0 ≤ (C+1)*B := mul_nonneg (by positivity) hB
  have hSmall : |a-A| ≤ δ*((C+1)*B) :=
    ha.trans (by nlinarith only [mul_nonneg hC.le (mul_nonneg hδ.le hB)])
  have h := _root_.Location.stage_payment_with_rate_error A a ((C+1)*B) δ q
    hScale hδ.le hq hq' hSmall hA
  have hq₂ : q ≤ 2 := by linarith only [le_abs_self (q-1),hq',hδ₀]
  have hErr : δ*(q+1) ≤ e/(C+1) := by
    have h' := mul_le_mul hδ₁ (show q+1 ≤ 3 by linarith only [hq₂])
      (show 0 ≤ q+1 by linarith only [hq]) (by positivity : 0 ≤ e/(6*(C+1)))
    refine h'.trans ?_
    have heq : e/(6*(C+1))*3 = (e/(C+1))/2 := by field_simp; ring
    rw [heq]
    linarith only [show 0 ≤ e/(C+1) by positivity]
  refine le_trans ?_ h
  have hFin := mul_le_mul_of_nonneg_right hErr hScale
  have heq : e/(C+1)*((C+1)*B) = e*B := by field_simp
  rw [heq] at hFin
  linarith only [hFin]

private theorem contraction_payment_algebra (r T p x : ℝ) (hT : T ≠ 0) :
    (r*p/(1-p))*(-x) = (r*T)*(-(p/(1-p))*(x/T)) := by
  calc
    _ = (T*T⁻¹)*(r*p/(1-p)*(-x)) := by rw [mul_inv_cancel₀ hT,one_mul]
    _ = _ := by rw [div_eq_mul_inv x T]; ring

private theorem expansion_payment_algebra (r T j p k x : ℝ) (hT : T ≠ 0) :
    (r*j*p*k)*x = (r*T)*(j*p*k*(x/T)) := by
  field_simp

set_option maxHeartbeats 1500000 in
/-- The concrete two-leg payment inequality of §19.10, without an
initial end spend. The centered energy, not the total expansion
weight, sets the asymptotic error scale. -/
theorem location_weighted_payment {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (hf : ∀ i, ShiftedTest (d := (s.params i).d) (familyTest (s.family i)))
    (u w v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hu : ∀ i, Antitone (u i)) (hw : ∀ i, Monotone (w i))
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hOrig : Tendsto (fun i => testDistance (s.params i).d (locationPathInitial hs ε hε.le i)
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0))
    (hY : Tendsto (locationGain hs ε) atTop (𝓝 0))
    (B : ℕ → ℝ) (hB : ∀ᶠ i in atTop, 0 < B i) (C : ℝ) (hC : 0 < C)
    (hWeights : ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      let T := (locationEndSteps a ε:ℝ)/a.r
      let U := (locationExpansionCount a ε:ℝ)/a.r
      (∀ x, 0 ≤ u i x ∧ 0 ≤ w i x) ∧ (∑ x,u i x) = T ∧ (∑ x,w i x) = U ∧
      (a.r:ℝ)*(∑ x,(u i x-T/L)^2) ≤ C*(B i)^2 ∧
      (a.r:ℝ)*(∑ x,(w i x-U/L)^2) ≤ C*(B i)^2)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hFlat : ∀ᶠ i in atTop, let a := s.params i
      let M := locationCoreWidth a ε
      ∀ j < locationExpansionCount a ε, let m := M+j
        ∀ x y : Fin m, m-q i ≤ x.val → m-q i ≤ y.val →
          meshProbability (location_path_widths hs ε hε.le i).2.2.2.2.2 (w i) x =
          meshProbability (location_path_widths hs ε hε.le i).2.2.2.2.2 (w i) y) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      (∑ x,v i x*(w i x-u i x))-δ*B i ≤ √(2*Real.pi)*locationGain hs ε i := by
  intro δ hδ
  let T i := (locationEndSteps (s.params i) ε:ℝ)/(s.params i).r
  let U i := (locationExpansionCount (s.params i) ε:ℝ)/(s.params i).r
  let e := δ/2
  let η := min 1 (e/(6*(C+1)))
  have he : 0 < e := by unfold e; positivity
  have hη : 0 < η := by unfold η; positivity
  have hη₀ : η ≤ 1 := min_le_left _ _
  have hη₁ : η ≤ e/(6*(C+1)) := min_le_right _ _
  have hLeftNorm := hWeights.mono fun i hi =>
    (show ((s.params i).r:ℝ)*(∑ x,(u i x-T i/((s.params i).r*(s.params i).d:ℕ))^2) ≤ C*(B i)^2
      from hi.2.2.2.1)
  have hRightNorm := hWeights.mono fun i hi =>
    (show ((s.params i).r:ℝ)*(∑ x,(w i x-U i/((s.params i).r*(s.params i).d:ℕ))^2) ≤ C*(B i)^2
      from hi.2.2.2.2)
  have hLeft := location_contraction_pairing_uniform hs ε hε.le hf u w v hu hw hV hMax hOrig hY B T hB C hC hLeftNorm η hη
  have hRight := location_expansion_pairing_uniform hs ε hε.le hf u w v hu hw hV hMax hOrig hY B U hB C hC hRightNorm η hη
  have hRateL := location_contraction_rate_uniform hs η hη
  have hRateR := location_expansion_rate_uniform hs hq η hη
  have hSpend := location_extreme_step_properties hs hCase ε hε hε₁
  filter_upwards [hLeft,hRight,hRateL,hRateR,hV,hWeights,hFlat,hB,hSpend,
    (parameter_growth hs).2.eventually_gt_atTop 0] with i hl hr hrl hrr hvi hwi hfi hbi hSp hd₀
  let a := s.params i
  let L := a.r*a.d
  let M := locationCoreWidth a ε
  let h := locationEndSteps a ε
  let J := locationExpansionCount a ε
  let f := locationPathInitial hs ε hε.le i
  let ℓ := locationPathLeft hs ε hε.le i (u i)
  let z := locationPathRight hs ε hε.le i (w i) (hw i)
  let g := contractionPathFinal ℓ f
  let μ (j : ℕ) := expectation (slice (M+(h-j)) a.d) (contractionPath ℓ f j)
  let ν (j : ℕ) := expectation (slice (M+j) a.d) (expansionPath z g j)
  let c := √(2*Real.pi)
  let A := -(∑ x,v i x*u i x)
  let D := ∑ x,v i x*w i x
  obtain ⟨hN,hL,hM,hdM,hM₀,hL₀⟩ := location_path_widths hs ε hε.le i
  change M+h = a.n at hN
  change M+J = L at hL
  change a.N₀ ≤ M at hM
  change a.d ≤ M at hdM
  have h₀ : 0 < h := hSp.1.trans_le hSp.2.1
  have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hMJ : h ≤ J := by omega
  have hJ : 0 < J := h₀.trans_le hMJ
  have hr₀ : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hT : 0 < T i := div_pos (by exact_mod_cast h₀) hr₀
  have hU : 0 < U i := div_pos (by exact_mod_cast hJ) hr₀
  have hMass (j : ℕ) : ∑ k,ℓ j k = 1 := mesh_probability_sum (Nat.succ_pos _) hL₀ (u i)
  have hNLeft (j : ℕ) (k : Fin (M+(h-(j+1))+1)) : 0 ≤ ℓ j k := mesh_probability_nonneg hL₀ (u i) k
  have hProp (j : ℕ) := location_path_right_properties hs ε hε.le i (w i) (hw i) j
  have hf' := location_path_initial_shifted hs ε hε.le i (hf i)
  have hg := contraction_path_final_shifted ℓ hMass hNLeft f hf'
  have hShift (j : ℕ) : ShiftedTest (d := a.d) (expansionPath z g j) := by
    induction j with
    | zero => exact hg
    | succ j ih => exact weighted_suffix_expansion_shifted (z j) (hProp j).2.1 (hProp j).1 _ ih
  have hPosA : |A| ≤ (C+1)*B i := by
    unfold A
    rw [abs_neg]
    exact nominal_pairing_bound (v i) (u i) (a.r:ℝ) (T i) C (B i)
      hr₀ hC hbi.le hvi.2.1 hvi.2.2 hwi.2.2.2.1
  have hPosD : |D| ≤ (C+1)*B i := by
    exact nominal_pairing_bound (v i) (w i) (a.r:ℝ) (U i) C (B i)
      hr₀ hC hbi.le hvi.2.1 hvi.2.2 hwi.2.2.2.2
  have hPayL (j : ℕ) (hj : j < h) : A-e*B i ≤ (h:ℝ)*(c*(μ (j+1)-μ j)) := by
    let k := M+(h-(j+1))
    let p := (a.d:ℝ)/(k+1:ℕ)
    let q := (a.r:ℝ)*p/(1-p)
    let b := _root_.Location.regressionCoeff (univ : Row (k+1)) a.d (contractionStage ℓ f j hj)
    let y := downwardMeshWeight (m := k+1) hL₀ (u i)
    have heq : ℓ j = fun x => y x/(T i) := by
      unfold ℓ locationPathLeft
      rw [mesh_probability_eq hL₀ (u i) (fun x => (hwi.1 x).1) (hwi.2.1.symm ▸ hT),hwi.2.1]
    have hk : M ≤ k+1 := by unfold k; omega
    have hk' : k+1 ≤ M+h := by unfold k; omega
    have hkL : k+1 ≤ L := hk'.trans (hN.le.trans hn)
    have hRate : 0 ≤ q ∧ |q-1| ≤ η := hrl (k+1) (hM.trans hk) hkL
    have hApprox : |(-(∑ x,b x*y x))-A| ≤ η*B i := by
      have h : |(∑ x,b x*y x)-(∑ x,v i x*u i x)| ≤ η*B i := hl j hj
      unfold A
      have heq : -(∑ x,b x*y x)- -(∑ x,v i x*u i x) = -((∑ x,b x*y x)-(∑ x,v i x*u i x)) := by ring
      rwa [heq,abs_neg]
    have hPay := payment_stage_bound hC hbi.le he hη hη₀ hη₁ hRate.1 hRate.2 hApprox hPosA
    have hGain := contraction_stage_gain hd₀ hdM ℓ hMass f j hj
    change c*(μ (j+1)-μ j) = -(p/(1-p))*(∑ x,ℓ j x*b x) at hGain
    refine hPay.trans_eq ?_
    rw [hGain]
    have hSum : (∑ x,ℓ j x*b x) = (∑ x,b x*y x)/(T i) := by
      rw [heq,sum_div]
      exact sum_congr rfl fun x _ => by ring
    rw [hSum]
    have hCount : (h:ℝ) = (a.r:ℝ)*T i := by
      change (h:ℝ) = (a.r:ℝ)*((h:ℝ)/a.r)
      field_simp
    rw [hCount]
    exact contraction_payment_algebra _ _ _ _ hT.ne'
  have hPayR (j : ℕ) (hj : j < J) : D-e*B i ≤ (J:ℝ)*(c*(ν (j+1)-ν j)) := by
    let m := M+j
    let p := (a.d:ℝ)/m
    let q' := (a.r:ℝ)*(1-(a.d:ℝ)/(m+1))*p*(1-1/((q i:ℝ)+1))
    let b := _root_.Location.regressionCoeff (univ : Row m) a.d (expansionPath z g j)
    let y := downwardMeshWeight (m := m) hL₀ (w i)
    let p₀ := meshProbability (m := m) hL₀ (w i)
    have heq : p₀ = fun x => y x/(U i) := by
      unfold p₀
      rw [mesh_probability_eq hL₀ (w i) (fun x => (hwi.1 x).2) (hwi.2.2.1.symm ▸ hU),hwi.2.2.1]
    have hmL : m ≤ L := (Nat.add_le_add_left hj.le M).trans_eq hL
    have hRate : 0 ≤ q' ∧ |q'-1| ≤ η := hrr m (hM.trans (Nat.le_add_right _ _)) hmL
    have hApprox : |(∑ x,b x*y x)-D| ≤ η*B i := hr j hj.le
    have hPay := payment_stage_bound hC hbi.le he hη hη₀ hη₁ hRate.1 hRate.2 hApprox hPosD
    have hD : a.d < m := by
      have hi : a.d+2 ≤ m := (location_stage_width_bound hs i m (hM.trans (Nat.le_add_right _ _)) hmL).2
      omega
    have hGain := expansion_stage_payment hd₀ hD (expansionPath z g j) (hShift j) p₀
      (z j) (hProp j).2.1 (hProp j).1 (q i) ((hProp j).2.2.2 (q i) (hfi j hj)) (hProp j).2.2.1
    change (1-(a.d:ℝ)/(m+1))*p*(1-1/((q i:ℝ)+1))*(∑ x,p₀ x*b x) ≤
      c*(ν (j+1)-ν j) at hGain
    refine hPay.trans ?_
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hGain (Nat.cast_nonneg J))
    have hSum : (∑ x,p₀ x*b x) = (∑ x,b x*y x)/(U i) := by
      rw [heq,sum_div]
      exact sum_congr rfl fun x _ => by ring
    rw [hSum]
    have hCount : (J:ℝ) = (a.r:ℝ)*U i := by
      change (J:ℝ) = (a.r:ℝ)*((J:ℝ)/a.r)
      field_simp
    rw [hCount]
    exact expansion_payment_algebra _ _ _ _ _ _ hU.ne'
  have hJoin : μ h = ν 0 :=
    (contraction_path_final_mean (d := a.d) ℓ f).symm
  have hInitial : μ 0 = expectation (slice a.n a.d) (familyTest (s.family i)) :=
    location_path_initial_mean hs ε hε.le i
  have hTotal := _root_.Location.two_leg_stage_payment h J h₀ hJ μ ν hJoin c A D (e*B i) hPayL hPayR
  have hBound : ν J-μ 0 ≤ locationGain hs ε i := by
    rw [hInitial]
    exact location_weighted_path_total_gain hs ε hε.le i (hf i) (u i) (w i) (hw i)
  refine (le_of_eq ?_).trans (hTotal.trans (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)))
  unfold A D e
  rw [show (∑ x,v i x*(w i x-u i x)) = (∑ x,v i x*w i x)-(∑ x,v i x*u i x) by
    simp only [mul_sub,sum_sub_distrib]]
  ring

end Window.Location
