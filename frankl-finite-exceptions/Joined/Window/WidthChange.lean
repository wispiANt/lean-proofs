module

public import Joined.Window.WidthBandLimit
public import Joined.Window.WidthMiddle

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window

private theorem block_misses_le_scale {s : Sequence} {K L : ℕ → ℕ}
    (h : LittleO (fun i => ((block (s.params i) (K i)).filter
      (fun X => X ∉ block (s.params i) (L i))).card)
      (fun i => (block (s.params i) (K i)).card)) :
    ∀ᶠ i in atTop, ((block (s.params i) (K i)).card : ℝ) ≤
      2 * (block (s.params i) (L i)).card := by
  filter_upwards [h (1/2) (by norm_num)] with i hi
  let B := block (s.params i) (K i)
  let C := block (s.params i) (L i)
  have hEq : B.filter (fun X => X ∉ C) = B \ C := by ext X; simp
  change |(((B.filter (fun X => X ∉ C)).card : ℕ) : ℝ)| ≤ 1/2 * |(B.card : ℝ)| at hi
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hEq] at hi
  have hInter : ((B ∩ C).card : ℝ) ≤ C.card := by
    exact_mod_cast card_le_card inter_subset_right
  have hCard : ((B \ C).card : ℝ) + (B ∩ C).card = B.card := by
    exact_mod_cast card_sdiff_add_card_inter B C
  linarith only [hCard, hInter, hi]

/-- The relative symmetric difference of the two blocks tends to zero
under the width-change assumptions in §21.2. -/
theorem width_block_change : WidthBlockChange := by
  intro c₁ hc₁ s K K' hs hP hP' hA hMove hSmall
  let a := s.params
  let L i := min (K i) (K' i)
  let U i := max (K i) (K' i)
  let v i := U i - L i
  have hEq (i : ℕ) : L i + v i = U i :=
    Nat.add_sub_of_le ((min_le_left _ _).trans (le_max_left _ _))
  have hV (i : ℕ) : (v i : ℝ) = |(K' i : ℝ) - K i| := by
    rcases le_total (K i) (K' i) with h | h
    · have hr : (K i : ℝ) ≤ K' i := by exact_mod_cast h
      simp [v, U, L, min_eq_left h, max_eq_right h, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr hr)]
    · have hr : (K' i : ℝ) ≤ K i := by exact_mod_cast h
      simp [v, U, L, min_eq_right h, max_eq_left h, Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr hr)]
  have hPL : PureWidths s L := by
    filter_upwards [hP, hP'] with i hi hi'
    rcases le_total (K i) (K' i) with h | h
    · simpa only [L, min_eq_left h] using hi
    · simpa only [L, min_eq_right h] using hi'
  have hPU : PureWidths s U := by
    filter_upwards [hP, hP'] with i hi hi'
    rcases le_total (K i) (K' i) with h | h
    · simpa only [U, max_eq_right h] using hi'
    · simpa only [U, max_eq_left h] using hi
  have hPLv : PureWidths s (fun i => L i + v i) := by
    simpa only [hEq] using hPU
  have hML : LittleO (fun i => (L i : ℝ) - K i) (fun i => K i) := by
    intro ε hε
    filter_upwards [hMove ε hε] with i hi
    rcases le_total (K i) (K' i) with h | h
    · simp [L, min_eq_left h]; positivity
    · simpa only [L, min_eq_right h] using hi
  have hMU : LittleO (fun i => (U i : ℝ) - K i) (fun i => K i) := by
    intro ε hε
    filter_upwards [hMove ε hε] with i hi
    rcases le_total (K i) (K' i) with h | h
    · simpa only [U, max_eq_right h] using hi
    · simp [U, max_eq_left h]; positivity
  have hc : 0 < c₁ / 4 := by positivity
  have hAL := width_move_assumption hc₁ hs hP hPL hA hML
  have hAU := width_move_assumption hc₁ hs hP hPU hA hMU
  have hMoveH {Q : ℕ → ℕ} (hPQ : PureWidths s Q)
      (hMQ : LittleO (fun i => (Q i : ℝ) - K i) (fun i => K i)) :
      Tendsto (fun i => (v i : ℝ) * (Split.pure (a i) (Q i)).H^2) atTop (𝓝 0) := by
    have hr := width_move_scale hc₁ hs hP hPQ hA hMQ
    have he := hSmall.mul (hr.pow 2)
    simp only [one_pow, zero_mul] at he
    apply he.congr'
    filter_upwards [(central_scale hs hP hA).2] with i hi
    rw [← hV i]
    have hH : 0 < (Split.pure (a i) (K i)).H := hi.1
    field_simp [show (Split.pure (s.params i) (K i)).H ≠ 0 from hH.ne'] <;> rfl
  have hLow : LittleO (fun i => ((block (a i) (L i)).filter
        (fun X => X ∉ block (a i) (U i))).card)
      (fun i => (block (a i) (L i)).card) := by
    apply block_misses_littleO_of_middle_band hc hs hPL hAL
    intro A η τ hApos hη hτ
    simpa only [ite_true, hEq] using
      (width_middle_band hc hs true hPL hPLv (by simpa using hAL)
        (by simpa using hMoveH hPL hML) A η τ hApos hη hτ)
  have hUp : LittleO (fun i => ((block (a i) (U i)).filter
        (fun X => X ∉ block (a i) (L i))).card)
      (fun i => (block (a i) (U i)).card) := by
    apply block_misses_littleO_of_middle_band hc hs hPU hAU
    intro A η τ hApos hη hτ
    simpa only [ite_false, Bool.false_eq_true, hEq] using
      (width_middle_band hc hs false hPL hPLv (by simpa only [Bool.false_eq_true, ite_false, hEq] using hAU)
        (by simpa only [Bool.false_eq_true, ite_false, hEq] using hMoveH hPU hMU)
        A η τ hApos hη hτ)
  intro ε hε
  filter_upwards [hLow (ε / 3) (by positivity), hUp (ε / 3) (by positivity),
    block_misses_le_scale hLow, block_misses_le_scale hUp]
    with i hLow hUp hLc hUc
  let B := block (a i) (L i)
  let C := block (a i) (U i)
  have hB : B.filter (fun X => X ∉ C) = B \ C := by ext X; simp
  have hC : C.filter (fun X => X ∉ B) = C \ B := by ext X; simp
  change |(((B.filter (fun X => X ∉ C)).card : ℕ) : ℝ)| ≤ ε / 3 * |(B.card : ℝ)| at hLow
  change |(((C.filter (fun X => X ∉ B)).card : ℕ) : ℝ)| ≤ ε / 3 * |(C.card : ℝ)| at hUp
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hB] at hLow
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hC] at hUp
  have hSum : (relDistance B C : ℝ) = ((B \ C).card : ℝ) + (C \ B).card := by
    unfold relDistance
    have hd : Disjoint (B \ C) (C \ B) := disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
    exact_mod_cast card_union_of_disjoint hd
  have hRight : (relDistance B C : ℝ) ≤ ε * (C.card : ℝ) := by
    change (B.card : ℝ) ≤ 2 * C.card at hLc
    nlinarith only [hSum, hLow, hUp, mul_le_mul_of_nonneg_left hLc (show 0 ≤ ε/3 by positivity)]
  have hLeft : (relDistance B C : ℝ) ≤ ε * (B.card : ℝ) := by
    change (C.card : ℝ) ≤ 2 * B.card at hUc
    nlinarith only [hSum, hLow, hUp, mul_le_mul_of_nonneg_left hUc (show 0 ≤ ε/3 by positivity)]
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  rcases le_total (K i) (K' i) with h | h
  · simpa only [B, C, a, L, U, min_eq_left h, max_eq_right h] using hLeft
  · have hSym : relDistance C B = relDistance B C := by unfold relDistance; rw [union_comm]
    rw [← hSym] at hRight
    simpa only [B, C, a, L, U, min_eq_right h, max_eq_left h] using hRight

theorem width_change : Stmt_21_2 :=
  width_change_iff_block.mpr width_block_change

theorem minimal_width : Stmt_22_2 :=
  penalized_width_of_block_change width_block_change

end Window
