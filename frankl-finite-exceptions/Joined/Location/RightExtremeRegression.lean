module

public import Joined.Location.EndCovariance
public import Joined.Location.RightExtremeGain

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem suffix_count_inter_compl {L d b : ℕ} (X : Row L) (hX : X.card = d) :
    (X ∩ (initialSegment L b)ᶜ).card = d-prefixCount b X := by
  have h := card_sdiff_add_card_inter X (initialSegment L b)
  rw [hX] at h
  change (X ∩ (initialSegment L b)ᶜ).card = d-(X ∩ initialSegment L b).card
  have he : X \ initialSegment L b = X ∩ (initialSegment L b)ᶜ := by
    ext x
    simp
  rw [he] at h
  omega

/-- The right extreme covariance controls the regression on the end
cell with the actual surplus-rank comparison included. -/
theorem right_extreme_regression_average {L d b i h : ℕ} (hd₀ : 0 < d)
    (hb : b < L) (hd : d < L) (hi : 0 < i) (hh : i ≤ h)
    (f : Test L) (hf : ShiftedTest (d := d) f) (cell : Fin L → ℕ)
    (hCell : ∀ x y : Fin L, cell x = cell y →
      (x ∈ (initialSegment L b)ᶜ ↔ y ∈ (initialSegment L b)ᶜ))
    (hμ : (d:ℝ)/L*(L-b:ℕ) < 1)
    (hR₀ : (1:ℝ)/2 ≤ _root_.Location.rightEndLikelihood L (L-b) d i 0) :
    let A := (initialSegment L b)ᶜ
    let B := L-b
    let p := naturalRankWeight L d b d
    let μ := (d:ℝ)/L*B
    let V := μ*(1-(B:ℝ)/L)
    let Y := expectation (slice L d) (cappedTest hd.le h f)-expectation (slice L d) f
    μ*|(∑ j ∈ A, _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) j)/B| ≤
      √(2*Real.pi)*(Y/(p*((i:ℝ)/(2*B))))^(5/6:ℝ)*(momC 6*(V^3+V))^(1/6:ℝ) := by
  intro A B p μ V Y
  have hCard : A.card = B := by unfold A B; rw [card_compl,Fintype.card_fin,card_initialSegment hb.le]
  have hA : A.Nonempty := by rw [← card_pos,hCard]; exact Nat.sub_pos_of_lt hb
  have hc := end_covariance_regression hd₀ hd A hA cell hCell f
  dsimp only at hc
  rw [hCard] at hc
  have hF : smean (univ : Row L) d (fun X => f X*((X ∩ A).card:ℝ)) =
      smean (univ : Row L) d (fun X => f X*((d-prefixCount b X:ℕ):ℝ)) :=
    smean_congr fun X _ hX => by rw [show (X ∩ A).card = d-prefixCount b X from suffix_count_inter_compl X hX]
  rw [hF] at hc
  change √(2*Real.pi)*
      (smean (univ : Row L) d (fun X => f X*((d-prefixCount b X:ℕ):ℝ))-
        smean (univ : Row L) d f*μ) =
    μ*(∑ j ∈ A, _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) j)/B at hc
  have h := right_extreme_end_gain hb hd.le hi hh f hf hμ hR₀
  change |smean (univ : Row L) d (fun X => f X*(((d-prefixCount b X:ℕ):ℝ)-μ))| ≤ _ at h
  have he : smean (univ : Row L) d (fun X => f X*(((d-prefixCount b X:ℕ):ℝ)-μ)) =
      smean (univ : Row L) d (fun X => f X*((d-prefixCount b X:ℕ):ℝ))-
        smean (univ : Row L) d f*μ := by
    simp only [mul_sub,smean_sub,mul_comm _ μ,smean_mul_left]
  have hμ₀ : 0 ≤ μ := by unfold μ; positivity
  rw [he] at h
  have hc' := congrArg abs hc
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_div_assoc,abs_mul,abs_of_nonneg hμ₀] at hc'
  rw [← hc',mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Window.Location
