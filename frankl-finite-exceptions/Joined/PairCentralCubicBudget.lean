module

public import Joined.PairRoundingBoxInputs
public import Joined.PairRoundingCenteredFields
public import Joined.PrivateRankAverageBounds
public import Joined.RoundingFieldCentralCubic

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

set_option maxHeartbeats 750000 in
/-- The actual central pair field inherits the summed hidden cubic
moment bound. The rank test's twelfth moment supplies the other
cubic budget for the cutoff. -/
theorem pair_central_cubic_budget (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S R : ℕ → ℝ)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hF : (pairRoundingFields D).Valid S R)
    (C : ℝ) (hC : 0 ≤ C)
    (hHidden : ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      let f := D.tests i
      (∑ j : PairFieldIndex (D.M i), let G := signedPairRankField f j
        (𝔼 X ∈ G.rows b, |G.test X-G.center|^3)^(1/3 : ℝ)) ≤ C*S i)
    (hMom : BigO (fun i => (D.tests i).average (fun o u => |((D.tests i).cutoff o u : ℝ)|^12))
      (fun i => (S i)^12)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      (D.tests i).average (fun o _ => (|pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)|/S i)^3)+
        (D.tests i).average (fun o u => (|((D.tests i).cutoff o u : ℝ)|/S i)^3) ≤ B := by
  obtain ⟨K,c,hK,hc',hV⟩ := hF
  obtain ⟨B,hB,hM⟩ := hMom
  have hBox := pair_rounding_box_inputs D R c (hV.mono fun i h => by
    dsimp only
    intro j
    obtain ⟨hTest,hInside,hOutside,hField⟩ := h.2.2 j
    refine ⟨hTest,hInside,hOutside,fun X hx hy => ?_⟩
    have H := hField X hx hy
    refine ⟨H.1,?_⟩
    have hMode := H.2
    generalize ((pairRoundingFields D).field i j).mode = mode at hMode ⊢
    cases mode <;> exact hMode)
  refine ⟨C^3+(1+B),by positivity,?_⟩
  filter_upwards [hS,hHidden,hBox,hM,hD.2.2.2.2,pair_window_room D c₁ hc hD 1]
    with i hSi hHi hBoxi hMi hf hRoom
  let b := Split.pure (D.s.params i) (D.K i)
  let f := D.tests i
  let F (j : PairFieldIndex (D.M i)) := signedPairRankField f j
  obtain ⟨hm,hPos,hG,hK',hG',_,_⟩ := hRoom
  change 9*b.K ≤ b.m at hK'
  change 9*b.g ≤ b.N at hG'
  have hk : b.K ≤ b.m := by omega
  have hg : b.g ≤ b.N := by omega
  have hR : (0 : ℝ) ≤ R i := (zero_le_one.trans hSi.1).trans hSi.2
  have hScaled : 0 < S i := zero_lt_one.trans_le hSi.1
  have hBoxj (j : PairFieldIndex (D.M i)) :=
    rounding_field_box_geometry b hm (F j) 0 (R i) c (by simpa only [Nat.cast_zero]) (by omega)
      (by simpa only [Nat.add_zero] using hk) (by simpa only [Nat.add_zero] using hg) (hBoxi.2 j)
  have hCen (j : PairFieldIndex (D.M i)) :=
    (hBoxj j).2 b.K b.g (by omega) (by omega) (by omega) (by omega)
  have hI (j : PairFieldIndex (D.M i)) : HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.K ≤ (F j).insideSize) (b.K+(F j).insideSize ≤ b.m) (F j).mode := by
    have H := (hCen j).2
    generalize (F j).mode = mode at H ⊢
    have hC₁ : 0 ≤ c*(b.K : ℝ) := by positivity
    cases mode
    · exact_mod_cast (show (b.K : ℝ) ≤ (F j).insideSize by linarith only [H.1,hC₁])
    · exact_mod_cast (show (b.K : ℝ)+((F j).insideSize : ℝ) ≤ b.m by linarith only [H.1,hC₁])
  have hO (j : PairFieldIndex (D.M i)) : HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.g ≤ (F j).outsideSize) (b.g+(F j).outsideSize ≤ b.N) (F j).mode := by
    have H := (hCen j).2
    generalize (F j).mode = mode at H ⊢
    have hC₁ : 0 ≤ c*(b.g : ℝ) := by positivity
    cases mode
    · exact_mod_cast (show (b.g : ℝ) ≤ (F j).outsideSize by linarith only [H.2,hC₁])
    · exact_mod_cast (show (b.g : ℝ)+((F j).outsideSize : ℝ) ≤ b.N by linarith only [H.2,hC₁])
  let G (o : ChainOrders b) := pairProjectionFieldValue f ((chainOfOrders o).row 0)
  have hCubic : (𝔼 o : ChainOrders b, |G o|^3)^(1/3 : ℝ) ≤ C*S i := by
    have H := rounding_field_central_cubic b hm F hk hg hI hO (fun j => (hCen j).1)
    have hEq (o : ChainOrders b) : G o = ∑ j : PairFieldIndex (D.M i),
        ((F j).value b ((chainOfOrders o).row 0)-(F j).center) :=
      pair_rounding_sum_centered D i ((chainOfOrders o).row 0)
    simp only [hEq]
    exact H.trans hHi
  have hCubic' : (𝔼 o : ChainOrders b, |G o|^3) ≤ (C*S i)^3 := by
    have H := pow_le_pow_left₀ (Real.rpow_nonneg
      (expect_nonneg fun o _ => pow_nonneg (abs_nonneg (G o)) 3) _) hCubic 3
    rw [← Real.rpow_natCast,← Real.rpow_mul
      (expect_nonneg fun o _ => pow_nonneg (abs_nonneg (G o)) 3)] at H
    norm_num at H
    exact H
  have hOne : f.average (fun o _ => (|G o|/S i)^3) ≤ C^3 := by
    simp only [div_pow,private_rank_average_div_const]
    have H := private_rank_average_choice_bound f hf (fun o _ => |G o|^3) ((C*S i)^3)
      (fun _ => hCubic')
    refine (div_le_div_of_nonneg_right H (pow_nonneg hScaled.le _)).trans_eq ?_
    rw [mul_pow,mul_div_cancel_right₀ _ ((pow_pos hScaled _).ne')]
  have hMom' : f.average (fun o u => |(f.cutoff o u : ℝ)|^12) ≤ B*(S i)^12 := by
    refine (le_abs_self _).trans ?_
    change |f.average (fun o u => |(f.cutoff o u : ℝ)|^12)| ≤ B*|(S i)^12| at hMi
    rwa [abs_of_nonneg (pow_nonneg hScaled.le _)] at hMi
  have hTwo : f.average (fun o u => (|(f.cutoff o u : ℝ)|/S i)^3) ≤ 1+B := by
    refine (private_rank_average_cubic_from_twelfth f hf _ hScaled).trans (add_le_add (le_refl 1) ?_)
    exact (div_le_iff₀ (pow_pos hScaled 12)).mpr hMom'
  exact add_le_add hOne hTwo

end WindowRanks
