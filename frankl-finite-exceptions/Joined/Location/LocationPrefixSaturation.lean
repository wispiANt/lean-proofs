module

public import Joined.Location.PrefixPaymentDirection
public import Joined.Location.ResidualMassGeometry

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The benchmark and the first clip bound any feasible residual
payment by the benchmark plus an arbitrarily small relative error. -/
theorem location_residual_payment_upper (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (C : ℝ) (hC : 0 < C)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧ maxAbs (v i) ≤ C*firstClipBudget hs ε i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y))
    (hS : (locationClipped hs ε v).Valid ε)
    (hDef : LittleO (locationClipped hs ε v).deficit (firstClipBudget hs ε))
    (ρ : ℕ → ℝ) (hρ : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 2*(s.params i).locationZ) :
    ∀ e > 0, ∀ᶠ i in atTop, locationPrefixBudget (s.params i) ε (ρ i) (v i) →
      ρ i ≤ (1+e)*(s.params i).locationZ := by
  let c := √(2*Real.pi)
  let B := firstClipBudget hs ε
  let Z i := (s.params i).locationZ
  obtain ⟨_,hB,_,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  obtain ⟨M,hM,hGain⟩ := location_gain_benchmark_bound H hs hCase hf ε hε hε₁ K hLoc
  have hBZ : ∀ᶠ i in atTop, B i ≤ (M+1)*Z i := by
    filter_upwards [hGain,(location_benchmark_scale_limit hs hCase).2] with i hi hz
    rw [abs_of_pos hz] at hi
    have hj := (le_abs_self _).trans hi
    change locationGain hs ε i+Z i ≤ (M+1)*Z i
    linarith only [hj]
  intro e he
  let δ := e/(4*(M+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : (δ+δ)*(M+1) = e/2 := by unfold δ; field_simp; ring
  have hUp := location_first_clip_payment_upper hs hCase hf ε hε hε₁ v C hC
    (hV.mono fun _ hi => ⟨hi.2.1,hi.2.2.1,hi.2.2.2.1⟩) hB hDef δ hδ
  have hDown := location_residual_payment_lower H hs hCase hf ε hε hε₁ K hLoc v C hC hV hS ρ hρ δ hδ
  filter_upwards [hUp,hDown,hBZ,location_benchmark s hs hCase K hLoc (e/2) (by positivity)] with
    i hU hL hb hBenchmark
  intro hFit
  have hL' := hL hFit
  rw [mul_add] at hU
  have hSmall := mul_le_mul_of_nonneg_left hb (show 0 ≤ δ+δ by positivity)
  rw [← mul_assoc,he'] at hSmall
  rw [add_mul] at hSmall
  nlinarith only [hU,hL',hBenchmark,hSmall]

/-- At any sufficiently small fixed inflation, a first clipped score
has a nearly optimal, nearly parallel prefix. -/
theorem location_prefix_saturation (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/64) :
    let ε := η/4800
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ,
      (∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = (s.params i).r) ∧
      Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) ∧
      Tendsto (fun i => testDistance (s.params i).d (familyTest (s.family i))
        (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, let a := s.params i
        let L := a.r*a.d
        ∃ m : ℕ, 0 < m ∧ m < L ∧
          |((m:ℝ)/L)/a.locationX-1| ≤ 12*√(2*η) ∧
          (∑ x,(v i x-normalizedNegativePrefix L m a.r x)^2)/(a.r:ℝ) ≤ 2*η) := by
  intro ε
  let t := √(2*η)
  let α := 1200*ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₂ : ε ≤ 1/2400 := by dsimp [ε]; linarith only [hη₁]
  have hε₁ : ε ≤ 1/1000 := hε₂.trans (by norm_num)
  have hα : α = η/4 := by unfold α ε; ring
  have hα₁ : 0 < 1-α := by rw [hα]; linarith only [hη₁]
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t^2 = 2*η := Real.sq_sqrt (by positivity)
  have ht₁ : t ≤ 1/2 := by nlinarith only [htSq,hη₁,ht₀]
  have hαt : α ≤ t := by rw [hα]; nlinarith only [htSq,ht₀,ht₁,mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
  obtain ⟨v,C,_,_,hC,_,hS,hV,_,_,hDef⟩ := location_first_clip_application H hs hCase hf ε hε hε₁ K hLoc
  have hV' : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧ maxAbs (v i) ≤ C*firstClipBudget hs ε i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y) :=
    hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.2.1,hi.2.2.2.1⟩
  obtain ⟨hB,_,_,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  have hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => by unfold maxAbs; positivity)
      (hV'.mono fun _ hi => hi.2.2.2.1) (by simpa only [mul_zero] using hB.const_mul C)
  have hY : Tendsto (locationGain hs ε) atTop (𝓝 0) := location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc
  have hFit := location_pullback_fit hs ε v (hV'.mono fun _ hi => hi.2.2.2.2)
    (location_clipped_reference_fit hs hCase hf ε hε hε₁ v hS hY)
  refine ⟨v,hV'.mono (fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩),hMax,hFit,?_⟩
  let ρ i := locationResidualZ (s.params i) ε/(1-η)
  have hη₂ : 0 < 1-η := by linarith only [hη₁]
  have hGeo := residual_objective_and_fraction hs hCase ε hε hε₂
  have hρ : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 2*(s.params i).locationZ := by
    filter_upwards [hGeo,(location_benchmark_scale_limit hs hCase).2] with i hi hz
    exact ⟨div_nonneg ((mul_nonneg hα₁.le hz.le).trans hi.1) hη₂.le,
      (div_le_iff₀ hη₂).2 (hi.2.1.trans (by
        have h : η ≤ 1/2 := by linarith only [hη₁]
        nlinarith only [mul_le_mul_of_nonneg_right h hz.le]))⟩
  have hNo : ∀ᶠ i in atTop, ¬ locationPrefixBudget (s.params i) ε (ρ i) (v i) := by
    filter_upwards [location_residual_payment_upper H hs hCase hf ε hε hε₁ K hLoc v C hC hV'
      hS hDef ρ hρ (η/2) (by positivity),hGeo,(location_benchmark_scale_limit hs hCase).2] with i hi hG hz
    intro hFit
    have h' := hi hFit
    change locationResidualZ (s.params i) ε/(1-η) ≤ (1+η/2)*(s.params i).locationZ at h'
    have h'' := ((div_le_iff₀ hη₂).1 h')
    have hG' : (1-α)*(s.params i).locationZ ≤ locationResidualZ (s.params i) ε := hG.1
    rw [hα] at hG'
    nlinarith only [h'',hG',mul_pos hη hz,mul_nonneg (sq_nonneg η) hz.le]
  filter_upwards [hNo,hV',hGeo,residual_mass_geometry hs hCase ε hε hε₂,
    location_parameters_positive hs hCase,(parameter_growth hs).2.eventually_gt_atTop 0] with i hi hV hG hM hAB hd
  let a := s.params i
  let L := a.r*a.d
  let A := locationResidualA a ε
  let B := locationResidualB a ε
  let z := locationResidualZ a ε
  let x (j : Fin L) := ((j.val+1:ℕ):ℝ)/(L:ℝ)
  let load := prefixPaymentLoad (v i) a.r z
  have hr : 0 < a.r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
  have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
  have hL : 0 < L := Nat.mul_pos hr hd
  have hA : 0 < A := hM.2.2.2.2.1
  have hB : 0 < B := hM.2.2.2.2.2
  have hLoad j := prefix_payment_load_bound hr hd (v i) hV.2.1 hV.2.2.1 A B hA.le hB.le j
  have hNo' : ¬ ∀ j, load j/(1-η) ≤ A*(1-x j)+B*x j := by
    intro h
    apply hi
    intro j
    have hj := h j
    unfold load prefixPaymentLoad at hj
    change ρ i*(-(∑ x with x ≤ j,v i x)/(a.r:ℝ)) ≤ _
    unfold ρ
    convert hj using 1 <;> ring
  obtain ⟨j,hj,hNear⟩ := _root_.Location.prefix_saturation A B η x load hA hB hη.le
    (by linarith only [hη₁]) prefix_fraction_range hLoad hNo'
  have hDen : 0 < 2*√(A*B*(x j*(1-x j))) := by
    by_contra! hz
    have hz' : 2*√(A*B*(x j*(1-x j))) = 0 := le_antisymm hz (by positivity)
    have h : load j ≤ 2*√(A*B*(x j*(1-x j))) := hLoad j
    rw [hz'] at h hj
    linarith only [h,hj]
  have hJL : j.val+1 < L := by
    by_contra! h
    have he : j.val+1 = L := by have := j.isLt; omega
    have hxEq : x j = 1 := by unfold x; rw [he,div_self (by exact_mod_cast hL.ne')]
    rw [hxEq] at hDen
    norm_num at hDen
  let m := j.val+1
  let e := normalizedNegativePrefix L m a.r
  have hdir := prefix_payment_correlation hr hd (v i) hV.2.1 A B hA hB j hJL
  have hCorr : 1-η ≤ (∑ y,v i y*e y)/(a.r:ℝ) := by
    rw [hdir.2.2]
    exact (lt_div_iff₀ hDen).2 hj |>.le
  have hE := _root_.Location.unit_score_distance_le (univ : Finset (Fin L)) (v i) e
    (1/(a.r:ℝ)) η
    (by rw [hV.2.2.1,one_div_mul_cancel hr'.ne'])
    (by rw [hdir.2.1,one_div_mul_cancel hr'.ne'])
    (by rw [one_div_mul_eq_div]; exact hCorr)
  refine ⟨m,Nat.succ_pos _,hJL,?_,by rwa [← one_div_mul_eq_div]⟩
  let x₀ := a.locationX
  let x₁ := locationResidualX a ε
  have hx₀ : 0 < x₀ := div_pos hAB.1 (add_pos hAB.1 (hAB.1.trans_le hAB.2))
  have hx₁ : 0 < x₁ := div_pos hA (add_pos hA hB)
  have hR := _root_.Location.relative_width_of_stability hx₁ ht₀ (by linarith only [ht₁]) hNear
  have hd₁ : |x j/x₁-1| ≤ 4*t := hR.trans ((div_le_iff₀ (by linarith only [ht₁] : 0 < 1-t)).2
    (by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]))
  have hx₂ : x₁/x₀ ≤ 1/(1-α) := (div_le_iff₀ hx₀).2
    (hG.2.2.2.trans_eq (by ring))
  have hαHalf : α ≤ 1/2 := by rw [hα]; linarith only [hη₁]
  have hx₃ : x₁/x₀ ≤ 2 := hx₂.trans ((div_le_iff₀ hα₁).2 (by linarith only [hαHalf]))
  have hx₄ : 1-α ≤ x₁/x₀ := (le_div_iff₀ hx₀).2 hG.2.2.1
  have hd₂ : |x₁/x₀-1| ≤ 2*t := by
    apply abs_le.mpr
    have he := sub_le_sub_right hx₂ 1
    rw [div_sub_one hα₁.ne',sub_sub_cancel] at he
    have h₂ : α/(1-α) ≤ 2*t := (div_le_iff₀ hα₁).2
      (by nlinarith only [hαt,mul_nonneg ht₀ (sub_nonneg.mpr hαHalf)])
    exact ⟨by linarith only [hx₄,hαt,ht₀],he.trans h₂⟩
  change |x j/x₀-1| ≤ 12*t
  rw [show x j/x₀-1 = (x j/x₁-1)*(x₁/x₀)+(x₁/x₀-1) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (div_pos hx₁ hx₀)]
  have h := mul_le_mul hd₁ hx₃ (div_pos hx₁ hx₀).le (by positivity : 0 ≤ 4*t)
  linarith only [h,hd₂,ht₀]

end Window.Location
