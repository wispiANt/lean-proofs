module

public import Joined.Location.CappedDeletionComposition
public import Joined.Location.ClippingBand
public import Joined.Location.LocationHomogeneous
public import Joined.Location.OrientedEndRegression

@[expose] public section

namespace Window.Location

open Finset LastTools

set_option maxHeartbeats 700000 in
/-- At either growing end strip, the actual regression average is
paid by the excess gain with the explicit Bernstein error. -/
theorem location_end_average_bound {S₀ : Sequence} (hs : S₀.Base) (ε : ℝ) (j : ℕ)
    (hf : ShiftedTest (d := (S₀.params j).d) (familyTest (S₀.family j)))
    (hr : 8 ≤ (S₀.params j).r) (hd : 0 < (S₀.params j).d)
    (b i : ℕ) (σ : Bool) :
    let S := locationHomogeneous S₀ ε
    let a := S₀.params j
    let L := a.r*a.d
    let B := if σ then L-b else b
    let A := if σ then (initialSegment L b)ᶜ else initialSegment L b
    let s := (B:ℝ)/a.r
    let Y := S.average j (locationG0 S₀ hs ε j)-S.average j (S.test j)
    let h := locationEndSteps a ε
    0 < b → b < L → 0 < i → i ≤ h → a.d ≤ L-i →
    2*i ≤ B → 1 ≤ s →
    (∀ x y : Fin L, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
      (x ∈ initialSegment L b ↔ y ∈ initialSegment L b)) →
    4*((i:ℝ)/a.r)/s^(1/3:ℝ)+8*((i:ℝ)/a.r)^2/s ≤ 1/2 →
    (i:ℝ)/a.r*|(∑ x ∈ A,locationRegression S₀ ε j x)/B| ≤
      2*√(2*Real.pi)*Y+
      (i:ℝ)/B*√(2*Real.pi)*(3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ))) := by
  intro S a L B A s Y h hb hbL hi hh hd' hiB hS₁ hCell hError
  let F := familyTest (S₀.family j)
  let f : Test L := deletionTest a.d F
  let q := locationCellWidth a ε
  let c := √(2*Real.pi)
  let W := 3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ))
  have hB : 0 < B := by cases σ; exact hb; exact Nat.sub_pos_of_lt hbL
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hr' : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 8).trans_le hr)
  have hd₀ : 0 < a.d := hd
  have hdn : a.d ≤ a.n := by have hN : a.t+a.d ≤ a.n := (hs.1 j).1.2.2; omega
  have hn : a.n ≤ L := by
    have h := (hs.1 j).2.2.1
    change 0 ≤ (L:ℤ)-(a.n:ℤ) at h
    exact_mod_cast sub_nonneg.mp h
  have hf' : ShiftedTest (d := a.d) f := deletion_test_shifted hdn hn F hf
  change 8 ≤ a.r at hr
  have hDense : 4*a.d ≤ L := Nat.mul_le_mul_right _ (by omega : 4 ≤ a.r)
  have hdL : a.d < L := (show a.d < 4*a.d by omega).trans_le hDense
  have hRate : (a.d:ℝ)/L = 1/(a.r:ℝ) := by
    have hd' : (0:ℝ) < a.d := by exact_mod_cast hd₀
    unfold L
    push_cast
    field_simp
  have hS : (a.d:ℝ)/L*B = s := by rw [hRate]; unfold s; ring
  obtain ⟨lo,h₁,hBand,hSmall,hFour,hTail⟩ :=
    clipping_band_geometry hr hd₀ hB hiB hS₁ hError
  have hY : expectation (slice L a.d) (cappedTest hdL.le h f)-expectation (slice L a.d) f ≤ Y := by
    have hMean : expectation (slice L a.d) f = S.average j (S.test j) :=
      (cell_average_mean a.d (cellIndex q) f).symm
    have hCap : expectation (slice L a.d) (cappedTest hdn h F) = S.average j (locationG0 S₀ hs ε j) :=
      (cell_average_mean a.d (cellIndex q) (cappedTest hdn h F)).symm
    have hh' : expectation (slice L a.d) (cappedTest hdL.le h f) ≤
        expectation (slice L a.d) (cappedTest hdn h F) := by
      unfold expectation
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun X hX => capped_deletion_composition_le hdn hn le_rfl F hf X hX)
        (Nat.cast_nonneg ((slice L a.d).card))
    change _ ≤ S.average j (locationG0 S₀ hs ε j)-S.average j (S.test j)
    rw [← hCap,← hMean]
    exact sub_le_sub_right hh' _
  have hs₀ : 1 ≤ (a.d:ℝ)/L*B := hS.symm ▸ hS₁
  have hSmall' (k : ℕ) (hLo : lo ≤ k) (hHi : k < h₁) :
      4*(i:ℝ)*|(k:ℝ)-(a.d:ℝ)/L*B|/B+8*((a.d:ℝ)/L)*(i:ℝ)^2/B ≤ 1/2 := by
    rw [hS]
    exact hSmall k hLo hHi
  have hTail' (k : ℕ) (hk : k ∈ range (a.d+1) \ Icc lo h₁) :
      ((a.d:ℝ)/L*B)^(2/3:ℝ) ≤ |(k:ℝ)-(a.d:ℝ)/L*B| := by
    rw [hS]
    exact hTail k hk
  have hC := oriented_end_regression hd₀ hdL hb hbL hi hh hd' hDense σ f hf' (cellIndex q)
    hCell hs₀ hiB hBand hSmall' hFour hTail'
  change (i:ℝ)/(2*B)*(((a.d:ℝ)/L*B)*|(∑ x ∈ A, locationRegression S₀ ε j x)/B|) ≤
    c*((expectation (slice L a.d) (cappedTest hdL.le h f)-expectation (slice L a.d) f)+
      (i:ℝ)/(2*B)*(3*√((a.d:ℝ)/L*B)*Real.exp (-(1/8:ℝ)*((a.d:ℝ)/L*B)^(1/3:ℝ)))) at hC
  rw [hS] at hC
  have h' := hC.trans (mul_le_mul_of_nonneg_left
    (add_le_add hY (le_refl ((i:ℝ)/(2*B)*W))) (Real.sqrt_nonneg _))
  have he : (i:ℝ)/(2*B)*s = ((i:ℝ)/a.r)/2 := by unfold s; field_simp
  rw [← mul_assoc,he] at h'
  change (i:ℝ)/a.r*|(∑ x ∈ A, locationRegression S₀ ε j x)/B| ≤
    2*c*Y+(i:ℝ)/B*c*W
  convert mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

end Window.Location
