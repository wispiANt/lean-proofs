module

public import Joined.CentralCutoffConditionalNorm
public import Joined.PairRoundingBoxInputs
public import Joined.PairRoundingCenteredFields
public import Joined.PrivateRankAverageBounds
public import Joined.RoundingFieldBoxVariation
public import Joined.RoundingWindowSmallBudgets

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

set_option maxHeartbeats 820000 in
/-- The actual §24.3 field changes by o(S) in square-root mean between
the central observation and the actual private cutoff. The quadratic
bound uses the two corrected hidden margins separately. -/
theorem pair_stopped_box_variation (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S R : ℕ → ℝ)
    (hSR : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hR : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P))
    (hMR : ∀ᶠ i in atTop, (D.M i : ℝ) ≤ R i)
    (hV : (pairRoundingFields D).Valid S R) :
    LittleO (fun i => (D.tests i).average (fun o u =>
      (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row ((D.tests i).cutoff o u))-
        pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0))^2)) (fun i => (S i)^2) := by
  obtain ⟨C,c,hC,hc',hV⟩ := hV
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
  have hTiny := (rounding_window_small_budgets D c₁ hc hD S R hSR hR).1
  let C₀ := 256*(1/c+1/(c*c₁))*C^2
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hKLarge : ∀ᶠ i in atTop, 2 ≤ c*(D.K i : ℝ) ∧ 2 ≤ c*c₁*(D.K i : ℝ) := by
    let Q := ⌈max (2/c) (2/(c*c₁))⌉₊
    filter_upwards [tendsto_atTop.mp hD.2.2.1.1 Q] with i hi
    have H := (Nat.le_ceil (max (2/c) (2/(c*c₁)))).trans
      (show (Q : ℝ) ≤ D.K i by exact_mod_cast hi)
    exact ⟨by nlinarith only [(div_le_iff₀ hc').mp ((le_max_left _ _).trans H)],
      by nlinarith only [(div_le_iff₀ (mul_pos hc' hc)).mp ((le_max_right _ _).trans H)]⟩
  intro ε hε
  let η := ε/(1+C₀)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [hSR,hMR,hV,hBox,hKLarge,pair_window_room D c₁ hc hD 6,
      hD.2.2.2.2,hD.2.2.1.2.1,(tendsto_order.mp hTiny).2 η hη]
    with i hSi hMi hVi hBoxi hLarge hRoom hf hg₀ hSmall
  let b := Split.pure (D.s.params i) (D.K i)
  let f := D.tests i
  let F (j : PairFieldIndex (D.M i)) := signedPairRankField f j
  let W := D.M i
  obtain ⟨hm,hK,hg,hK',hG',hW₁,hW₂⟩ := hRoom
  change 9*b.K ≤ b.m at hK'
  change 9*b.g ≤ b.N at hG'
  change 6*(W+1) ≤ b.K at hW₁
  change 6*(W+1) ≤ b.g at hW₂
  have hGap : c₁*(b.K : ℝ) ≤ b.g := hg₀
  change 2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*c₁*(b.K : ℝ) at hLarge
  have hLargeO : 2 ≤ c*(b.g : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hGap hc'.le
    nlinarith only [H,hLarge.2]
  let E := ∑ j, (F j).deviation b
  have hE₀ : 0 ≤ E := sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hE : E ≤ C*S i := by
    have H := Equiv.sum_comp (Fintype.equivFin (PairFieldIndex (D.M i))).symm
      (fun j => (F j).deviation b)
    change (∑ j, ((pairRoundingFields D).field i j).deviation b) = E at H
    rw [← H]
    exact hVi.2.1
  let L (o : ChainOrders b) (j : ℤ) := pairProjectionFieldValue f ((chainOfOrders o).row j)
  let A := 2*((2*(W : ℝ))/(c*(b.K : ℝ))+(2*(W : ℝ))/(c*(b.g : ℝ)))
  have hA : 0 ≤ A := by unfold A; positivity
  have hOne (u : Fin f.count) :
      (𝔼 o : ChainOrders b, (L o (f.cutoff o u)-L o 0)^2) ≤ 64*A*E^2 := by
    let offsets (o : ChainOrders b) :=
      (((b.K : ℤ)+f.cutoff o u).toNat,((b.g : ℤ)-f.cutoff o u).toNat)
    have hOffsets (o : ChainOrders b) := abs_le.mp (private_cutoff_abs_bound f hf o u)
    have H := rounding_field_box_variation b hm F W (R i) c hc' hMi hK hg
      (by omega) (by omega) (by omega) ⟨hLarge.1,hLargeO⟩ hBoxi.1 hBoxi.2
      offsets (fun _ => (b.K,b.g)) (fun o => by
        have h := hOffsets o
        have h₁ : -(W : ℤ) ≤ f.cutoff o u := by exact_mod_cast h.1
        have h₂ : f.cutoff o u ≤ (W : ℤ) := by exact_mod_cast h.2
        dsimp [offsets]
        omega) (fun _ => by omega)
    have hEq (o : ChainOrders b) : (∑ j, (F j).value b
          (rankPairRow b hm (orderedPrefix o.1 (offsets o).1,orderedPrefix o.2 (offsets o).2))) -
        (∑ j, (F j).value b (rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g))) =
        L o (f.cutoff o u)-L o 0 := by
      unfold L
      rw [pair_rounding_sum_centered D i,pair_rounding_sum_centered D i,sum_sub_distrib,sum_sub_distrib,
        chain_row_as_rank_pair hm,chain_row_as_rank_pair hm]
      simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast]
      change _ = (∑ j, (F j).value b
          (rankPairRow b hm (orderedPrefix o.1 (offsets o).1,orderedPrefix o.2 (offsets o).2)))-
        (∑ j, (F j).center)-((∑ j, (F j).value b
          (rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g)))-(∑ j, (F j).center))
      ring
    have H' : Real.sqrt (𝔼 o : ChainOrders b, (L o (f.cutoff o u)-L o 0)^2) ≤ 8*Real.sqrt A*E :=
      by simpa only [hEq,A,E] using H
    have H'' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H' 2
    rw [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,Real.sq_sqrt hA] at H''
    norm_num only at H''
    exact H''
  have hA' : 64*A ≤ 256*(1/c+1/(c*c₁))*((W : ℝ)/b.K) := by
    have hO : 0 < (b.g : ℝ) := by exact_mod_cast hg
    have hZ : 0 < c*c₁*(b.K : ℝ) := by
      have H : (0 : ℝ) < b.K := by exact_mod_cast hK
      positivity
    have hDiv : (2*(W : ℝ))/(c*(b.g : ℝ)) ≤ (2*(W : ℝ))/(c*c₁*(b.K : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hZ (by nlinarith only [mul_le_mul_of_nonneg_left hGap hc'.le])
    have H : 64*A ≤ 64*(2*((2*(W : ℝ))/(c*(b.K : ℝ))+(2*(W : ℝ))/(c*c₁*(b.K : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hDiv) (by norm_num)) (by norm_num)
    exact H.trans_eq (by
      have hK₀ : (b.K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      field_simp [hc'.ne',hc.ne',hK₀]
      <;> ring)
  have hWS : (W : ℝ) ≤ R i^2 := hMi.trans (by
    have H := hSi.1.trans hSi.2
    nlinarith only [mul_nonneg (sub_nonneg.mpr H) (zero_le_one.trans H)])
  have hBound : 64*A*E^2 ≤ C₀*(R i^2/(D.K i : ℝ))*(S i)^2 := by
    refine (mul_le_mul hA' (pow_le_pow_left₀ hE₀ hE 2) (sq_nonneg _) (by positivity)).trans ?_
    have H := div_le_div_of_nonneg_right hWS (Nat.cast_nonneg (α := ℝ) b.K)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity))
      (by positivity : 0 ≤ (C*S i)^2)).trans_eq ?_
    unfold C₀
    change _ = 256*(1/c+1/(c*c₁))*C^2*(R i^2/(b.K : ℝ))*(S i)^2
    ring
  have H := private_rank_average_choice_bound f hf (fun o u => (L o (f.cutoff o u)-L o 0)^2)
    (64*A*E^2) hOne
  have hB : C₀*(R i^2/(D.K i : ℝ)) ≤ ε := by
    have H := mul_le_mul_of_nonneg_left hSmall.le hC₀
    have H' : C₀*η ≤ ε := by
      unfold η
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 1+C₀ by positivity)).mpr
      nlinarith only [hε]
    exact H.trans H'
  have hNonneg : 0 ≤ f.average (fun o u => (L o (f.cutoff o u)-L o 0)^2) := by
    unfold PrivateRankTests.average Window.expectation
    exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
      mul_nonneg (hf.1 u) (sq_nonneg _)) (by positivity)
  have H' := (H.trans hBound).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg (S i)))
  change |f.average (fun o u => (L o (f.cutoff o u)-L o 0)^2)| ≤ ε*|(S i)^2|
  rwa [abs_of_nonneg hNonneg,abs_of_nonneg (sq_nonneg (S i))]

end WindowRanks
