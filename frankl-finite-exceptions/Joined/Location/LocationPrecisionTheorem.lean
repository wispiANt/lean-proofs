module

public import Joined.Location.PrecisionScaledTransfer
public import Joined.Location.RankTailScale

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

set_option maxHeartbeats 1900000 in
/-- Theorem 20.1 in the frame, using only the stated homogeneous
input. The second clipping score is transported on the two parts. -/
theorem precision_theorem (H : Stmt_H) : Stmt_20_1 := by
  classical
  intro s hs hCase hf K hLoc
  let ε : ℝ := 1/2000
  have hε : 0 < ε := by norm_num [ε]
  have hε₁ : ε ≤ 1/1000 := by norm_num [ε]
  obtain ⟨v,B,hB,hS,hVar,hV,hAuxLoss,hAuxTail,hCoarse⟩ :=
    location_refined_auxiliary H hs hCase hf ε hε hε₁ hLoc
  let a i := s.params i
  let h i := locationEndSteps (a i) ε
  let b i := Split.pure (a i) (K i)
  let b' i := Split.pure (auxiliaryParameters (a i) (h i)) (K i)
  let P i := (b i).P
  let D i := precisionPartSlope (b' i).m (v i)
  let σ i := precisionPartVariance (b' i).m (a i).r (v i)
  let Q i := (1+(a i).lam*σ i)/P i
  let q i := precisionOriginalWitness (a i) (K i) (h i) (v i)
  let V i := (q i).normalized (b i)
  let c i := precisionHomogeneousFactor (a i)*D i*P i
  let J i := rankBand (locationBandRadius (K i))
  let e i := (q i).budget (b i)/P i
  let C := 4*B+2
  obtain ⟨_,_,hGeo⟩ := precision_fixed_rank_data hs hCase hLoc ε hε hε₁
  have hK := location_rank_tendsto hs hCase hLoc
  have hPt : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hP := hPt.eventually_gt_atTop 0
  have hW : ∀ᶠ i in atTop,
      ((∀ x y : Fin (a i).n, x ≤ y → (x.val < (b i).m ↔ y.val < (b i).m) → (q i).coeff x ≤ (q i).coeff y) ∧
        (∑ x ∈ initialSegment (a i).n (b i).m,(q i).coeff x) = 0 ∧
        (∑ x ∈ univ \ initialSegment (a i).n (b i).m,(q i).coeff x) = 0 ∧
        maxAbs (q i).coeff ≤ C ∧ |(q i).intercept| ≤ C ∧
        (∀ x y : Fin (a i).n, x.val < (b i).m → (b i).m ≤ y.val → (q i).coeff x-(q i).coeff y ≤ 1) ∧
        0 ≤ (q i).scale ∧ (q i).scale^2 = (∑ x,((q i).coeff x)^2)/((a i).r:ℝ)) ∧
      σ i/32 ≤ (q i).scale^2/(K i:ℝ) ∧ (q i).scale^2/(K i:ℝ) ≤ 32*σ i := by
    filter_upwards [hGeo,hV,hK.eventually_gt_atTop 0] with i hg hv hk
    obtain ⟨hm,hm',hi,ho,hM,hN,_,hη₁,hη₂,hh,_⟩ := hg
    have hr : 0 < (a i).r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
    exact precision_original_witness_properties (a i) (K i) (h i) (v i) hv.1 hk hr B hB hm hm' hi ho
      ⟨hM,hN,hη₁,hη₂⟩ hv.2.2 hh
  have hScale : LittleO (fun i => (q i).scale^2) (fun i => (K i:ℝ)) := by
    intro η hη
    filter_upwards [hW,hK.eventually_gt_atTop 0,hVar.eventually_lt_const (show 0 < η/32 by positivity)] with
      i hw hk hσ
    have hk' : (0:ℝ) < K i := by exact_mod_cast hk
    rw [abs_of_nonneg (sq_nonneg _),abs_of_pos hk']
    have hh : σ i < η/32 := hσ
    exact (div_le_iff₀ hk').mp (hw.2.2.trans (by linarith only [hh]))
  have hRates : ∀ᶠ i in atTop, (P i)⁻¹ ≤ Q i ∧ Q i ≤ 32*e i := by
    filter_upwards [hW,hP] with i hw hp
    have hΛ : 0 ≤ (a i).lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have hσ : 0 ≤ σ i := precision_part_variance_nonneg _ _ _ (Nat.cast_nonneg _)
    constructor
    · change (P i)⁻¹ ≤ (1+(a i).lam*σ i)/P i
      rw [← one_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hΛ hσ)) hp.le
    · have hh : σ i ≤ 32*((q i).scale^2/(K i:ℝ)) := by linarith only [hw.2.1]
      have hh' := mul_le_mul_of_nonneg_left hh hΛ
      change (1+(a i).lam*σ i)/P i ≤ 32*((1+(a i).lam*(q i).scale^2/(K i:ℝ))/P i)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      calc
        _ ≤ 1+(a i).lam*(32*((q i).scale^2/(K i:ℝ))) := add_le_add_right hh' _
        _ = (1:ℝ)+32*((a i).lam*(q i).scale^2/(K i:ℝ)) := by ring
        _ ≤ 32*(1+(a i).lam*(q i).scale^2/(K i:ℝ)) := by linarith
  have hQ : ∀ᶠ i in atTop, 0 < Q i := (hP.and hRates).mono fun _ hi =>
    (inv_pos.mpr hi.1).trans_le hi.2.1
  have he : ∀ᶠ i in atTop, 0 ≤ e i := (hQ.and hRates).mono fun _ hi => by linarith only [hi.1,hi.2.2]
  have hc : ∀ᶠ i in atTop, (1:ℝ)/4 ≤ c i := by
    filter_upwards [hV,hP,hs.2.1.eventually_ge_atTop 2,(parameter_growth hs).2.eventually_gt_atTop 0] with i hv hp hr hd
    have hL : 2 ≤ (a i).r*(a i).d := hr.trans (Nat.le_mul_of_pos_right _ hd)
    have hD : (1/2:ℝ) ≤ D i*P i := (div_le_iff₀ hp).mp hv.2.2.2.1
    have hρ := (precision_homogeneous_factor_bounds (a i) hL).1
    unfold c
    rw [mul_assoc]
    exact (show (1:ℝ)/4 = (1/2)*(1/2) by norm_num).le.trans
      (mul_le_mul hρ hD (by norm_num) (by linarith only [hρ]))
  obtain ⟨hCL,hCT⟩ := location_central_precision_transfer H hs hCase hf ε hε hε₁ hLoc v B hB
    hS hVar hV hAuxLoss hAuxTail hCoarse
  have hRatio := precision_original_band_reweight hs hCase hLoc ε hε hε₁
  have hEnds := (location_end_step_properties hs hCase ε hε hε₁).mono fun _ hi => hi.1
  have hT := location_rank_tail_bounds hs hCase hLoc hEnds
  let t i := expectation (slice (a i).n (a i).d) (fun X => if (b i).offset X ∈ J i then 0 else 1)
  have hSmall : LittleO t Q := by
    let E i := 2*Real.exp (-(1/32:ℝ)*(Real.log (P i))^2)
    have hExp : LittleO E (fun i => (P i)⁻¹) := by
      have hh := (log_square_tail_littleO P hPt (1/32) 1 (by norm_num)).const_mul_left 2
      exact (Asymptotics.IsLittleO.bound (by simpa only [E,neg_one_mul,Real.rpow_neg_one] using hh :
        Asymptotics.IsLittleO atTop E (fun i => (P i)⁻¹)))
    intro η hη
    filter_upwards [hT,hExp η hη,hP,hQ,hRates,hPt.eventually_ge_atTop 1] with i hTail hExp hp hq hR hP₁
    have hLog := Real.log_nonneg (show 1 ≤ P i from hP₁)
    have hW : 0 ≤ P i*Real.log (P i) := mul_nonneg hp.le hLog
    have ht₀ : 0 ≤ t i := by
      unfold t expectation
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg fun X _ => by split <;> norm_num
    change |t i| ≤ η*|Q i|
    rw [abs_of_nonneg ht₀,abs_of_pos hq]
    change expectation (slice (a i).n (a i).d) (fun X =>
      if (b i).offset X ∈ rankBand ⌊P i*Real.log (P i)⌋₊ then 0 else 1) ≤ _
    rw [precision_tail_test_eq (b i) _ hW]
    rw [abs_of_pos (inv_pos.mpr hp)] at hExp
    exact hTail.1.trans (((le_abs_self _).trans hExp).trans (mul_le_mul_of_nonneg_left hR.1 hη.le))
  have hLoss : ∃ E : ℝ, 0 < E ∧ ∀ᶠ i in atTop,
      expectation (slice (a i).n (a i).d)
        (fun X => _root_.Location.clippedLoss (decide (X ∈ s.family i)) (c i*V i X)) ≤ E*e i := by
    obtain ⟨A,hA,hCL⟩ := hCL
    refine ⟨32*(2*A+1),by positivity,?_⟩
    filter_upwards [hCL,hSmall 1 one_pos,hRatio,hQ,hRates] with i hl ht hw hq hRates
    let F (X : Row (a i).n) := _root_.Location.clippedLoss (decide (X ∈ s.family i)) (c i*V i X)
    have h := precision_central_reweight (b i) (b' i) (J i) F 1 2 (by norm_num) (by norm_num)
      (fun X _ => precision_test_loss_range _ _) hw
    have ht' := (le_abs_self _).trans ht
    rw [one_mul,abs_of_pos hq] at ht'
    calc
      _ ≤ 2*(A*Q i)+1*(Q i) := h.trans (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num))
        (mul_le_mul_of_nonneg_left ht' (by norm_num)))
      _ = (2*A+1)*Q i := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hRates.2 (by positivity)).trans_eq (by ring)
  have hTail (δ : ℝ) (hδ : 0 < δ) : LittleO (fun i =>
      expectation (slice (a i).n (a i).d)
        (fun X => if c i*V i X < -δ then familyTest (s.family i) X else 0)) e := by
    intro η hη
    filter_upwards [hCT δ hδ (η/96) (by positivity),hSmall (η/96) (by positivity),hRatio,hQ,he,hRates] with
      i hCT ht hw hq he hr
    let F (X : Row (a i).n) := if c i*V i X < -δ then familyTest (s.family i) X else 0
    have hF (X : Row (a i).n) : F X ∈ Set.Icc (0:ℝ) 1 := by
      unfold F familyTest
      split <;> (try split) <;> norm_num
    have h := precision_central_reweight (b i) (b' i) (J i) F 1 2 (by norm_num) (by norm_num) (fun X _ => hF X) hw
    have hNon : 0 ≤ expectation (slice (a i).n (a i).d) F := by
      unfold expectation
      exact div_nonneg (sum_nonneg fun X _ => (hF X).1) (Nat.cast_nonneg _)
    change |expectation (slice (a i).n (a i).d) F| ≤ η*|e i|
    rw [abs_of_nonneg hNon,abs_of_nonneg he]
    rw [abs_of_pos hq] at hCT ht
    calc
      _ ≤ 2*(η/96*Q i)+1*(η/96*Q i) :=
        h.trans (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCT) (by norm_num))
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (by norm_num)))
      _ = η/32*Q i := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans_eq (by ring)
  exact ⟨q,⟨C,by unfold C; positivity,hW.mono fun _ hi => hi.1⟩,hScale,
    precision_finalize_losses q c hc he hLoss hTail⟩

end Window.Location
