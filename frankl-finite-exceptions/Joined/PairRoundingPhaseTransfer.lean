module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Joined.MatchingPartRecovery
public import Joined.PairRoundingScales

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

open Classical in
/-- The central noise phase factors through the two coefficient
vectors, each written in the corresponding ordered ground set. -/
noncomputable def pairRoundingMeanPhase (D : PairCutoffSequence) (S : ℕ → ℝ) (i : ℕ) : ℂ :=
  let b := Split.pure (D.s.params i) (D.K i)
  if hm : b.m ≤ (D.s.params i).n then
    matchingMeanLinearPhase (k := b.K) (fun x => D.coeff i (rankPairInside b hm x)) (S i)*
    matchingMeanLinearPhase (k := b.g) (fun y => D.coeff i (rankPairOutside b hm y)) (S i)
  else 1

/-- The actual joint central phase limit implies the required
integer-distance limit in the original full coordinates. -/
theorem pair_rounding_phase_transfer (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S : ℕ → ℝ)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSmall : LittleO S (fun i => (Split.pure (D.s.params i) (D.K i)).P))
    (hCenter : ∀ᶠ i in atTop, CenteredOnParts (Split.pure (D.s.params i) (D.K i)) (D.coeff i))
    (hEnergy : BigO (fun i => ∑ x, (D.coeff i x)^2) (fun i => (D.s.params i).r*(S i)^2))
    (hPhase : Tendsto (pairRoundingMeanPhase D S) atTop (𝓝 1)) :
    LittleO (fun i => ∑ x, (D.coeff i x - (round (D.coeff i x) : ℤ))^2)
      (fun i => (D.s.params i).r * (S i)^2) := by
  let a i := D.s.params i
  let b i := Split.pure (a i) (D.K i)
  let r i := ((a i).r : ℝ)
  obtain ⟨C,hC,hEn⟩ := hEnergy
  obtain ⟨i₀,h₀⟩ := eventually_atTop.mp
    ((pair_window_room D c₁ hc hD 2).and (hS.and (hCenter.and
      ((pair_window_part_rates D c₁ hc hD).and hEn))))
  let f i := i+i₀
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat i₀
  have h0 (i : ℕ) := h₀ (f i) (Nat.le_add_left ..)
  let m i := (b (f i)).m
  let n i := (b (f i)).N
  let k i := (b (f i)).K
  let l i := (b (f i)).g
  let R i := r (f i)
  let T i := S (f i)
  have hm (i : ℕ) : m i ≤ (a (f i)).n := (h0 i).1.1
  let c (i : ℕ) (x : Fin (m i)) := D.coeff (f i) (rankPairInside (b (f i)) (hm i) x)
  let d (i : ℕ) (y : Fin (n i)) := D.coeff (f i) (rankPairOutside (b (f i)) (hm i) y)
  have hTwo (i : ℕ) : 2 ≤ k i ∧ 2 ≤ l i ∧ 9*k i ≤ m i ∧ 9*l i ≤ n i := by
    obtain ⟨_,_,_,hK,hG,hK',hG'⟩ := (h0 i).1
    change 2 ≤ (b (f i)).K ∧ 2 ≤ (b (f i)).g ∧ _ ∧ _
    change 2*(D.M (f i)+1) ≤ (b (f i)).K at hK'
    change 2*(D.M (f i)+1) ≤ (b (f i)).g at hG'
    exact ⟨by omega,by omega,hK,hG⟩
  have hk (i : ℕ) : k i ≤ m i := by have H := hTwo i; omega
  have hl (i : ℕ) : l i ≤ n i := by have H := hTwo i; omega
  have hM (i : ℕ) : 0 < m i := by have H := hTwo i; omega
  have hN (i : ℕ) : 0 < n i := by have H := hTwo i; omega
  have hR (i : ℕ) : 0 < R i := by
    have H := (hD.1.1 (f i)).1.1
    change 0 < ((a (f i)).r : ℝ)
    exact_mod_cast (show 0 < (a (f i)).r from lt_of_lt_of_le (by decide) H)
  have hT (i : ℕ) : 1 ≤ T i := (h0 i).2.1
  have hMaps (i : ℕ) (g : Fin (a (f i)).n → ℝ) :
      (∑ x : Fin (m i), g (rankPairInside (b (f i)) (hm i) x)) =
        ∑ x ∈ initialSegment (a (f i)).n (m i), g x ∧
      (∑ x : Fin (n i), g (rankPairOutside (b (f i)) (hm i) x)) =
        ∑ x ∈ (initialSegment (a (f i)).n (m i))ᶜ, g x := by
    have hM₀ : (univ : Row (m i)).map (rankPairInside (b (f i)) (hm i)) =
        initialSegment (a (f i)).n (m i) := map_orderEmbOfFin_univ _ _
    have hN₀ : (univ : Row (n i)).map (rankPairOutside (b (f i)) (hm i)) =
        (initialSegment (a (f i)).n (m i))ᶜ := map_orderEmbOfFin_univ _ _
    constructor
    · rw [← hM₀,sum_map]
    · rw [← hN₀,sum_map]
  have hSplit (i : ℕ) (g : Fin (a (f i)).n → ℝ) :
      (∑ x : Fin (m i), g (rankPairInside (b (f i)) (hm i) x)) +
      (∑ x : Fin (n i), g (rankPairOutside (b (f i)) (hm i) x)) = ∑ x, g x := by
    rw [(hMaps i g).1,(hMaps i g).2,sum_add_sum_compl]
  have hCent (i : ℕ) : (∑ x, c i x) = 0 ∧ (∑ x, d i x) = 0 := by
    have H := (h0 i).2.2.1
    exact ⟨(hMaps i _).1.trans H.1,(hMaps i _).2.trans H.2⟩
  have hSq (i : ℕ) : (∑ x, (c i x)^2) ≤ C*R i*(T i)^2 ∧
      (∑ x, (d i x)^2) ≤ C*R i*(T i)^2 := by
    have H := (le_abs_self _).trans ((h0 i).2.2.2.2)
    have H' : (∑ x, (c i x)^2)+(∑ x, (d i x)^2) ≤ C*R i*(T i)^2 := by
      rw [hSplit i (fun x => (D.coeff (f i) x)^2)]
      simpa only [R,T,r,a,abs_of_nonneg (mul_nonneg (hR i).le (sq_nonneg _)),mul_assoc] using H
    exact ⟨(le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans H',
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans H'⟩
  have hRoom (u v : ℕ → ℕ)
      (hv : ∀ i, 0 < v i) (hu : ∀ i, 2 ≤ u i ∧ 9*u i ≤ v i)
      (hRate : ∀ i, R i*((u i : ℝ)/v i) ∈ Set.Icc (1/2 : ℝ) 2) :
      ∀ᶠ i in atTop, 2 ≤ u i ∧ (u i : ℝ)/v i ≤ 1/2 ∧ 1 ≤ T i ∧
        0 < R i ∧ (u i : ℝ)/v i ≤ 2/R i ∧ (v i : ℝ) ≤ 2*R i*u i := by
    apply Eventually.of_forall
    intro i
    have hV : (0 : ℝ) < v i := by exact_mod_cast hv i
    have hK : 9*(u i : ℝ) ≤ v i := by exact_mod_cast (hu i).2
    have hUpper := (le_div_iff₀ (hR i)).mpr (by
      simpa only [mul_comm (a := R i)] using (hRate i).2)
    have hLower : (1/2 : ℝ)*(v i : ℝ) ≤ R i*(u i : ℝ) :=
      (le_div_iff₀ hV).mp (by rw [mul_div_assoc]; exact (hRate i).1)
    exact ⟨(hu i).1,(div_le_iff₀ hV).mpr (by linarith only [hK,Nat.cast_nonneg (α := ℝ) (u i)]),
      hT i,hR i,hUpper,by linarith only [hLower]⟩
  have hRateM (i : ℕ) : R i*((k i : ℝ)/m i) ∈ Set.Icc (1/2 : ℝ) 2 := by
    have H := (h0 i).2.2.2.1.1
    exact ⟨H.1,H.2.trans (by norm_num)⟩
  have hRateN (i : ℕ) : R i*((l i : ℝ)/n i) ∈ Set.Icc (1/2 : ℝ) 2 := by
    have H := (h0 i).2.2.2.1.2
    exact ⟨(by norm_num : (1/2 : ℝ) ≤ 1).trans H.1,H.2⟩
  obtain ⟨hPopM,hPopN⟩ := pair_rounding_population_scales D c₁ hc hD S hSmall
  have hPoppM : Tendsto (fun i => R i*(T i)^2/(m i : ℝ)) atTop (𝓝 0) := hPopM.comp hf
  have hPoppN : Tendsto (fun i => R i*(T i)^2/(n i : ℝ)) atTop (𝓝 0) := hPopN.comp hf
  let A i := matchingMeanLinearPhase (k := k i) (c i) (T i)
  let B i := matchingMeanLinearPhase (k := l i) (d i) (T i)
  have hPhase' : Tendsto (fun i => A i*B i) atTop (𝓝 1) := (hPhase.comp hf).congr'
    (Eventually.of_forall fun i => by
      change pairRoundingMeanPhase D S (f i) = A i*B i
      unfold pairRoundingMeanPhase
      exact dif_pos (hm i))
  have hC' := matching_left_part_recovers_integer_coefficients m k c T R C 2 2 hM hk
    hC.le (by norm_num) (by norm_num) hT (hRoom k m hM (fun i => ⟨(hTwo i).1,(hTwo i).2.2.1⟩) hRateM)
    (Eventually.of_forall fun i => (hSq i).1) (Eventually.of_forall fun i => (hCent i).1)
    hPoppM B (fun i => matching_mean_linear_phase_norm_le_one (d i) (T i) (hT i)) hPhase'
  have hD' := matching_left_part_recovers_integer_coefficients n l d T R C 2 2 hN hl
    hC.le (by norm_num) (by norm_num) hT (hRoom l n hN (fun i => ⟨(hTwo i).2.1,(hTwo i).2.2.2⟩) hRateN)
    (Eventually.of_forall fun i => (hSq i).2) (Eventually.of_forall fun i => (hCent i).2)
    hPoppN A (fun i => matching_mean_linear_phase_norm_le_one (c i) (T i) (hT i))
    (by simpa only [mul_comm] using hPhase')
  let E i := (∑ x, integerDistanceSq (D.coeff i x))/(r i*(S i)^2)
  have hLim : Tendsto E atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat i₀).mp
    have H := hC'.add hD'
    simp only [add_zero] at H
    apply H.congr'
    exact Eventually.of_forall fun i => by
      change (∑ x, integerDistanceSq (c i x))/(R i*(T i)^2)+
        (∑ x, integerDistanceSq (d i x))/(R i*(T i)^2) = E (f i)
      rw [← add_div]
      exact congrArg (fun z : ℝ => z/(R i*(T i)^2))
        (hSplit i (fun x => integerDistanceSq (D.coeff (f i) x)))
  intro ε hε
  have hP := (tendsto_order.mp hLim).2 ε hε
  filter_upwards [hP,hS] with i hi hSi
  have hr : 0 < r i := by
    have H := (hD.1.1 i).1.1
    change 0 < ((a i).r : ℝ)
    exact_mod_cast (show 0 < (a i).r from lt_of_lt_of_le (by decide) H)
  have hPos := mul_pos hr (sq_pos_of_pos (zero_lt_one.trans_le hSi))
  have hi' := (div_lt_iff₀ hPos).mp hi
  have hN' : 0 ≤ ∑ x, (D.coeff i x-(round (D.coeff i x) : ℤ))^2 := sum_nonneg fun _ _ => sq_nonneg _
  simpa only [integerDistanceSq,abs_of_nonneg hPos.le,abs_of_nonneg hN',r,a] using hi'.le

end WindowRanks
