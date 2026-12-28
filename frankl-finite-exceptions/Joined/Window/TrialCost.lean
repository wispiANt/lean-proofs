module

public import Joined.Window.DiffuseStrip

@[expose] public section

open Finset

namespace Window

/-- If all the ranks up to the trial depth still reject a fixed fraction,
the half-window near the trial depth pays a definite precision cost. -/
theorem precision_cost_of_long_transition {a : Parameters} (b : Split a)
    (D : Family a.n) (q : PrecisionScore a.n)
    {δ atom : ℝ} (hδ : 0 ≤ δ) (hatom : 0 ≤ atom)
    {L : ℕ} (hL : 1 ≤ L) (hLP : (L : ℝ) ≤ b.P)
    (hS : 0 < (slice a.n a.d).card)
    (hIntercept : |q.intercept| ≤ (L : ℝ) / 8)
    (hLong : L < b.transition D δ)
    (hAtom : ∀ l ∈ Icc ((L + 1) / 2) L, atom ≤ b.W (-(l : ℤ)))
    (hMoment : ∀ l ∈ Icc ((L + 1) / 2) L,
      (∑ X ∈ b.rank (-(l : ℤ)), (score q.coeff X)^2) ≤
        (b.rank (-(l : ℤ))).card * ((δ / 2) * ((L : ℝ) / 8)^2)) :
    δ * (L : ℝ)^2 * atom / (16 * b.P) ≤
      expectation (slice a.n a.d) (fun X =>
        if |q.normalized b X| ≤ 5 then
          |q.normalized b X| * |familyTest D X - (if 0 ≤ q.normalized b X then 1 else 0)|
        else 0) := by
  classical
  let depths := Icc ((L+1)/2) L
  let ranks := depths.image (fun l : ℕ => -(l : ℤ))
  let event : ℤ → Row a.n → Prop := fun _ X => X ∉ D ∧ |score q.coeff X| ≤ (L : ℝ) / 8
  let f (X : Row a.n) : ℝ :=
    if |q.normalized b X| ≤ 5 then
      |q.normalized b X| * |familyTest D X - (if 0 ≤ q.normalized b X then 1 else 0)|
    else 0
  let weight := (L : ℝ) / (4 * b.P)
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hP : 0 < b.P := hLp.trans_le hLP
  have hScale : 0 < ((L : ℝ) / 8)^2 := sq_pos_of_pos (by positivity)
  have hPropagate (j : ℤ) (hj : j ∈ ranks) :
      δ / 2 * (b.rank j).card ≤ ((b.rank j).filter (event j)).card := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    let R := b.rank (-(l : ℤ))
    have hBounds := mem_Icc.mp hl
    have hl₁ : 1 ≤ l := by omega
    have hReject := (transition_spec b D hδ).2.2 l hl₁ (hBounds.2.trans_lt hLong)
    have hR : (0 : ℝ) < R.card := by
      by_contra! h
      have hz : R.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
      change δ < (((R \ D).card : ℝ) / R.card) at hReject
      rw [hz, Nat.cast_zero, div_zero] at hReject
      exact not_lt_of_ge hδ hReject
    have hRejected : δ * (R.card : ℝ) ≤ (R \ D).card :=
      (lt_div_iff₀ hR).mp hReject |>.le
    let bad := R.filter (fun X => (L : ℝ) / 8 < |score q.coeff X|)
    have hBad : (bad.card : ℝ) ≤ (δ / 2) * R.card := by
      have hSums : (bad.card : ℝ) * ((L : ℝ) / 8)^2 ≤
          ∑ X ∈ R, (score q.coeff X)^2 := by
        calc
          _ = ∑ _X ∈ bad, ((L : ℝ) / 8)^2 := by simp
          _ ≤ ∑ X ∈ bad, (score q.coeff X)^2 := by
            apply sum_le_sum
            intro X hX
            have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ (L : ℝ) / 8 by positivity)
              (mem_filter.mp hX).2.le 2
            simpa only [sq_abs] using hh
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      apply (mul_le_mul_iff_left₀ hScale).mp
      exact hSums.trans ((hMoment l hl).trans_eq (by ring))
    have hCover : R \ D ⊆ R.filter (event (-(l : ℤ))) ∪ bad := by
      intro X hX
      obtain ⟨hx, hd⟩ := mem_sdiff.mp hX
      by_cases h : (L : ℝ) / 8 < |score q.coeff X|
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, hd, le_of_not_gt h⟩)
    have hCard : (((R \ D).card : ℕ) : ℝ) ≤
        ((R.filter (event (-(l : ℤ)))).card : ℝ) + bad.card := by
      exact_mod_cast (card_le_card hCover).trans (card_union_le _ _)
    change δ / 2 * (R.card : ℝ) ≤ ((R.filter (event (-(l : ℤ)))).card : ℝ)
    linarith only [hBad, hRejected, hCard]
  have hCost (j : ℤ) (hj : j ∈ ranks) (X : Row a.n)
      (hX : X ∈ (b.rank j).filter (event j)) : weight ≤ f X := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    obtain ⟨hx, hd, hZ⟩ := mem_filter.mp hX
    have hOff := (mem_filter.mp hx).2
    have hHalf : (L : ℝ) / 2 ≤ l := by
      have h := (mem_Icc.mp hl).1
      have hz : L ≤ 2 * l := by omega
      have hr : (L : ℝ) ≤ 2 * l := by exact_mod_cast hz
      linarith only [hr]
    have hMax : (l : ℝ) ≤ L := by exact_mod_cast (mem_Icc.mp hl).2
    have hRes : q.residual b X = score q.coeff X + (l : ℝ) + q.intercept := by
      unfold PrecisionScore.residual
      rw [hOff, Int.cast_neg, Int.cast_natCast]
      ring
    have hLow : (L : ℝ) / 4 ≤ q.residual b X := by
      rw [hRes]
      have h1 := (neg_le_abs (score q.coeff X)).trans hZ
      have h2 := (neg_le_abs q.intercept).trans hIntercept
      linarith only [h1, h2, hHalf]
    have hHigh : q.residual b X ≤ 2 * b.P := by
      rw [hRes]
      have h1 := (le_abs_self (score q.coeff X)).trans hZ
      have h2 := (le_abs_self q.intercept).trans hIntercept
      linarith only [h1, h2, hMax, hLP]
    have hVN : 0 ≤ q.normalized b X := div_nonneg ((by positivity : 0 ≤ (L : ℝ) / 4).trans hLow) hP.le
    have hV₂ : q.normalized b X ≤ 2 := (div_le_iff₀ hP).mpr hHigh
    have hV : |q.normalized b X| ≤ 5 := by
      rw [abs_of_nonneg hVN]
      exact hV₂.trans (by norm_num)
    change weight ≤ (if |q.normalized b X| ≤ 5 then
      |q.normalized b X| * |familyTest D X - (if 0 ≤ q.normalized b X then 1 else 0)| else 0)
    simp only [ite_eq_left (hV₂.trans (by norm_num : (2 : ℝ) ≤ 5)), ite_eq_left hVN, abs_of_nonneg hVN, familyTest, ite_eq_right hd, zero_sub, abs_neg,
      abs_one, mul_one]
    change (L : ℝ) / (4 * b.P) ≤ q.residual b X / b.P
    rw [← div_div]
    exact div_le_div_of_nonneg_right hLow hP.le
  have hAtoms (j : ℤ) (hj : j ∈ ranks) : atom ≤ b.W j := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact hAtom l hl
  have hBound := strip_mass_bound_of_propagation b ranks f event (div_nonneg hδ (by norm_num))
    (show 0 ≤ weight by dsimp [weight]; positivity) hS hAtoms hPropagate hCost (by
      intro X _
      unfold f
      split <;> positivity)
  have hCount : (L : ℝ) / 2 ≤ ranks.card := by
    have hCard : ranks.card = L + 1 - ((L + 1) / 2) := by
      unfold ranks depths
      rw [card_image_of_injective _ (fun x y h => by omega), Nat.card_Icc]
    have hN : L ≤ 2 * ranks.card := by rw [hCard]; omega
    have hR : (L : ℝ) ≤ 2 * ranks.card := by exact_mod_cast hN
    linarith only [hR]
  have hLe : δ * (L : ℝ)^2 * atom / (16 * b.P) ≤
      (ranks.card : ℝ) * (δ / 2) * atom * weight := by
    calc
      _ = (L / 2 : ℝ) * (δ / 2) * atom * weight := by dsimp [weight]; ring
      _ ≤ _ := by gcongr
  exact hLe.trans hBound

end Window
