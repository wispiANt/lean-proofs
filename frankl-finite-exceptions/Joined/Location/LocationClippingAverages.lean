module

public import Joined.Location.ClippingTailLimit
public import Joined.Location.LocationClipIntervals
public import Joined.Location.LocationEndAverageBound
public import Joined.Location.LocationExtremeRate

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics
open scoped Topology

noncomputable def locationStripWidth (a : Parameters) (b : ℕ) (σ : Bool) : ℕ :=
  if σ then a.r*a.d-b else b

noncomputable def locationStripMean (s : Sequence) (ε : ℝ) (j b : ℕ) (σ : Bool) : ℝ :=
  let a := s.params j
  let A := if σ then (initialSegment (a.r*a.d) b)ᶜ else initialSegment (a.r*a.d) b
  (∑ x ∈ A,locationReference s ε j x)/locationStripWidth a b σ

/-- The concrete end average has the likelihood bound after normalizing
the regression and cancelling the factor of end width in the tail term. -/
theorem location_stripped_reference_bound {s : Sequence} (hs : s.Base) (ε : ℝ) (j : ℕ)
    (hf : ShiftedTest (d := (s.params j).d) (familyTest (s.family j)))
    (hr : 8 ≤ (s.params j).r) (hd : 0 < (s.params j).d) (b i : ℕ) (σ : Bool) :
    let a := s.params j
    let L := a.r*a.d
    let B := locationStripWidth a b σ
    let S := (B:ℝ)/a.r
    let h := locationEndSteps a ε
    let q := locationCellWidth a ε
    0 < b → b < L → 0 < i → i ≤ h → a.d ≤ L-i →
    2*i ≤ B → 1 ≤ S → 1/2 ≤ locationRegressionNorm s ε j →
    (∀ x y : Fin L, cellIndex q x = cellIndex q y →
      (x ∈ initialSegment L b ↔ y ∈ initialSegment L b)) →
    4*((i:ℝ)/a.r)/S^(1/3:ℝ)+8*((i:ℝ)/a.r)^2/S ≤ 1/2 →
    |locationStripMean s ε j b σ| ≤
      4*√(2*Real.pi)*locationGain hs ε j/((i:ℝ)/a.r)+
      2*√(2*Real.pi)*((3*√S*Real.exp (-(1/8:ℝ)*S^(1/3:ℝ)))/S) := by
  intro a L B S h q hb hbL hi hh hd' hiB hS hN hCell hError
  let c := √(2*Real.pi)
  let W := 3*√S*Real.exp (-(1/8:ℝ)*S^(1/3:ℝ))
  let N := locationRegressionNorm s ε j
  let e := (i:ℝ)/a.r
  let A := if σ then (initialSegment L b)ᶜ else initialSegment L b
  have hN₀ : 0 < N := (by norm_num : (0:ℝ) < 1/2).trans_le hN
  have hr₀ : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 8).trans_le hr)
  have hB : 0 < B := by cases σ; exact hb; exact Nat.sub_pos_of_lt hbL
  have hB₀ : (0:ℝ) < B := by exact_mod_cast hB
  have he : 0 < e := div_pos (by exact_mod_cast hi) hr₀
  have hP := location_end_average_bound hs ε j hf hr hd b i σ hb hbL hi hh hd' hiB hS hCell hError
  have hEq : locationStripMean s ε j b σ =
      (1/N)*((∑ x ∈ A,locationRegression s ε j x)/(B:ℝ)) := by
    change (∑ x ∈ A, (1/N)*locationRegression s ε j x)/(B:ℝ) = _
    rw [← mul_sum, mul_div_assoc]
  have hP' : |(∑ x ∈ A,locationRegression s ε j x)/(B:ℝ)| ≤
      (2*c*locationGain hs ε j)/e+c*(W/S) := by
    have hQ : e*|(∑ x ∈ A,locationRegression s ε j x)/(B:ℝ)| ≤
        2*c*locationGain hs ε j+(i:ℝ)/B*c*W := hP
    apply (le_of_mul_le_mul_left (a := e) ?_ he)
    have hE : e*((2*c*locationGain hs ε j)/e+c*(W/S)) =
        2*c*locationGain hs ε j+(i:ℝ)/B*c*W := by
      unfold e S
      have hi' : (0:ℝ) < i := by exact_mod_cast hi
      field_simp
    rwa [hE]
  rw [hEq,abs_mul,abs_of_pos (div_pos zero_lt_one hN₀)]
  have hN' : 1/N ≤ 2 := (div_le_iff₀ hN₀).2 (by linarith only [hN])
  calc
    _ ≤ 2*|(∑ x ∈ A,locationRegression s ε j x)/(B:ℝ)| :=
      mul_le_mul_of_nonneg_right hN' (abs_nonneg _)
    _ ≤ 2*((2*c*locationGain hs ε j)/e+c*(W/S)) :=
      mul_le_mul_of_nonneg_left hP' (by norm_num)
    _ = _ := by ring

end Window.Location

namespace Window.Location

open Filter Asymptotics
open scoped Topology

/-- If the end width is comparable to the first clipping scale, the
centered tail term is little-o of the first clipping budget. -/
theorem first_clip_tail_budget {s b : ℕ → ℝ}
    (hB : ∀ᶠ j in atTop, 0 < b j)
    (hT : Tendsto (fun j => (b j)^(-(1/4):ℝ)) atTop atTop)
    (hS : ∀ᶠ j in atTop, (b j)^(-(1/4):ℝ)/2 ≤ s j) :
    IsLittleO atTop (fun j => 3*√(s j)*Real.exp (-(1/8:ℝ)*(s j)^(1/3:ℝ))/s j) b := by
  have hSL : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hS,hT.eventually_ge_atTop (2*B)] with j hj hk
    have hk' : 2*B ≤ (b j)^(-(1/4):ℝ) := hk
    linarith only [hj,hk']
  have hTail := clipping_tail_isLittleO hSL 4
  refine hTail.trans_isBigO (IsBigO.of_bound 16 ?_)
  filter_upwards [hB,hS,hSL.eventually_gt_atTop 0] with j hj hsj hs₀
  simp only [Real.norm_eq_abs,abs_of_pos hj,abs_of_nonneg (Real.rpow_nonneg hs₀.le _)]
  have h₀ : 0 < (b j)^(-(1/4):ℝ) := Real.rpow_pos_of_pos hj _
  have hpow : (s j)^(-4:ℝ) ≤ ((b j)^(-(1/4):ℝ)/2)^(-4:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (half_pos h₀) hsj (by norm_num)
  refine hpow.trans_eq ?_
  rw [Real.div_rpow h₀.le (by norm_num),← Real.rpow_mul hj.le,
    show (-(1/4):ℝ)*(-4) = 1 by norm_num,Real.rpow_one,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_ofNat]
  norm_num
  ring

end Window.Location
