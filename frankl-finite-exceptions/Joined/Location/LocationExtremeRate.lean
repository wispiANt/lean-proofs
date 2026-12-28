module

public import Joined.Location.CappedDeletionComposition
public import Joined.Location.ExtremeCellGeometry
public import Joined.Location.ExtremeRate
public import Joined.Location.ExtremeStepGeometry
public import Joined.Location.LocationEndGainLimit
public import Joined.Location.PrecisionPlacement

@[expose] public section

namespace Window.Location

open Finset Filter LastTools

set_option maxHeartbeats 1200000 in
/-- The combined extreme-end gain bounds the maximum of the actual
cell regression, with a constant depending only on ε. -/
theorem location_extreme_regression_bound {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let S := locationHomogeneous s ε
      let Y := S.average i (locationG0 s hs ε i)-S.average i (S.test i)
      maxAbs (locationRegression s ε i) ≤ C*Y^(5/6:ℝ) := by
  let C := (4/ε)*√(2*Real.pi)*(128:ℝ)^(5/6:ℝ)*(2*momC 6)^(1/6:ℝ)
  have hC : 0 < C := by
    have := momC_pos 6
    unfold C
    positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [location_extreme_step_properties hs hCase ε hε hε₁,
    location_end_cells_geometry hs hCase ε hε hε₁,
    location_regression_data hs hCase hf ε hε hε₁ |>.1,
    location_end_tests_valid hs hCase hf ε hε hε₁,
    (parameter_growth hs).2.eventually_gt_atTop 0] with i hStep hGeo hReg hG hdi
  let a := s.params i
  let L := a.r*a.d
  let q := locationCellWidth a ε
  let k := locationExtremeSteps a ε
  let h := locationEndSteps a ε
  let S := locationHomogeneous s ε
  let F := familyTest (s.family i)
  let f : Test L := deletionTest a.d F
  let c := locationRegression s ε i
  let Y := S.average i (locationG0 s hs ε i)-S.average i (S.test i)
  let p := (a.d:ℝ)/L
  let α := cellBoundary L q 1
  let β := cellBoundary L q (L/q-1)
  let A := initialSegment L α
  let B := (initialSegment L β)ᶜ
  have hP : 0 ≤ p := by unfold p; positivity
  have hd : a.d ≤ a.n := by have h₁ : a.t+a.d ≤ a.n := (hs.1 i).1.2.2; omega
  have hn : a.n ≤ L := by
    have hu := (hs.1 i).2.2.1
    change 0 ≤ (L:ℤ)-(a.n:ℤ) at hu
    exact_mod_cast sub_nonneg.mp hu
  have hd₀ : 0 < a.d := hdi
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hRate : p = 1/(a.r:ℝ) := by
    have hd' : (0:ℝ) < a.d := by exact_mod_cast hd₀
    unfold p L
    push_cast
    field_simp
  have hf' : ShiftedTest (d := a.d) f := deletion_test_shifted hd hn F (hf.1 i)
  have hD : a.d < L := by
    have hD' := (Nat.mul_le_mul_right a.d ((by decide : 2 ≤ 3).trans (hs.1 i).1.1))
    exact (show a.d < 2*a.d by omega).trans_le hD'
  have hL : 0 < L := hd₀.trans hD
  obtain ⟨hk,hkh,hkD,hSpend⟩ := hStep
  obtain ⟨hq,_,hqL,_,_,hFiber⟩ := hGeo
  have hN : 0 < L/q := Nat.div_pos hqL hq
  have hCells := extreme_cells_are_intervals hq hqL
  have hA : ((univ : Row L).filter fun x => cellIndex q x = 0) = A := hCells.1
  have hB : ((univ : Row L).filter fun x => cellIndex q x = L/q-1) = B := hCells.2
  let x₀ : Fin L := ⟨0,hL⟩
  let x₁ : Fin L := ⟨L-1,by omega⟩
  have hx₀ : cellIndex q x₀ = 0 := by simp [cellIndex,x₀]
  have hx₁ : cellIndex q x₁ = L/q-1 := by
    apply (cell_index_interval hq (show L/q-1 < L/q by omega) x₁).2
    have hSpan := cell_boundary_span hq (show L/q-1 < L/q by omega)
    have hLast : cellBoundary L q (L/q-1+1) = L := by
      rw [show L/q-1+1 = L/q by omega,cellBoundary,ite_eq_right (lt_irrefl _)]
    rw [hLast] at hSpan ⊢
    have hs : q ≤ L-β := hSpan.1
    have hq' : 0 < q := hq
    have hβ : β < L := Nat.sub_pos_iff_lt.mp (hq'.trans_le hs)
    exact ⟨Nat.le_sub_one_of_lt hβ,x₁.isLt⟩
  have hCA : A.card = α := card_initialSegment (cell_boundary_le_length L q 1)
  have hCB : B.card = L-β := by
    unfold B
    rw [card_compl,Fintype.card_fin,card_initialSegment (cell_boundary_le_length _ _ _)]
  have hA_size := hFiber x₀
  rw [hx₀,hA,hCA] at hA_size
  have hB_size := hFiber x₁
  rw [hx₁,hB,hCB] at hB_size
  have hBL : β < L := by
    have hSize : 0 < ((L-β:ℕ):ℝ) := (div_pos (mul_pos hε hr) (by norm_num)).trans_le hB_size.1
    exact Nat.sub_pos_iff_lt.mp (by exact_mod_cast hSize)
  have hC_A (x y : Fin L) (he : cellIndex q x = cellIndex q y) : x ∈ A ↔ y ∈ A := by
    simp only [← hA,mem_filter,mem_univ,true_and,he]
  have hC_B (x y : Fin L) (he : cellIndex q x = cellIndex q y) : x ∈ B ↔ y ∈ B := by
    simp only [← hB,mem_filter,mem_univ,true_and,he]
  have hMu (b : ℕ) (hb : ε*(a.r:ℝ)/4 ≤ b ∧ (b:ℝ) ≤ ε*(a.r:ℝ)) :
      ε/4 ≤ p*b ∧ p*b ≤ ε := by
    rw [hRate]
    constructor
    · rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hr).mpr (by nlinarith only [hb.1])
    · rw [one_div_mul_eq_div]
      exact (div_le_iff₀ hr).mpr hb.2
  have hYA : expectation (slice L a.d) (cappedTest (hkD.trans (Nat.sub_le _ _)) h f)-
      expectation (slice L a.d) f ≤ Y := by
    have hMean : expectation (slice L a.d) f = S.average i (S.test i) :=
      (cell_average_mean a.d (cellIndex q) f).symm
    have hCap : expectation (slice L a.d) (cappedTest hd h F) =
        S.average i (locationG0 s hs ε i) := (cell_average_mean a.d (cellIndex q) (cappedTest hd h F)).symm
    have h' : expectation (slice L a.d) (cappedTest (hd.trans hn) h f) ≤
        expectation (slice L a.d) (cappedTest hd h F) := by
      unfold expectation
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun X hX => capped_deletion_composition_le hd hn le_rfl F (hf.1 i) X hX)
        (by positivity)
    change _ ≤ S.average i (locationG0 s hs ε i)-S.average i (S.test i)
    rw [← hCap,← hMean]
    exact sub_le_sub_right h' _
  have hY : 0 ≤ Y := by
    change 0 ≤ expectation (slice L a.d) (locationG0 s hs ε i)-
      expectation (slice L a.d) (locationF0 s ε i)
    apply sub_nonneg.mpr
    unfold expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hG.2.2.1) (by positivity)
  have hxA : x₀ ∈ A := by rw [← hA]; exact mem_filter.mpr ⟨mem_univ _,hx₀⟩
  have hxB : x₁ ∈ B := by rw [← hB]; exact mem_filter.mpr ⟨mem_univ _,hx₁⟩
  have hu (R : Row L) (x : Fin L) (hx : x ∈ R)
      (hConst : ∀ y ∈ R, c y = c x) :
      (∑ j ∈ R,c j)/(R.card:ℝ) = c x := cell_constant_average R c x hx hConst
  have hAc : (∑ j ∈ A,c j)/(α:ℝ) = c x₀ := by
    rw [← hCA]
    apply hu A x₀ hxA
    intro y hy
    apply hReg.2.2
    rw [hx₀]
    rw [← hA] at hy
    exact (mem_filter.mp hy).2
  have hBc : (∑ j ∈ B,c j)/((L-β:ℕ):ℝ) = c x₁ := by
    rw [← hCB]
    apply hu B x₁ hxB
    intro y hy
    apply hReg.2.2
    rw [hx₁]
    rw [← hB] at hy
    exact (mem_filter.mp hy).2
  have hl := hSpend α hA_size.1 hA_size.2 (cell_boundary_le_length _ _ _)
  have hr' := hSpend (L-β) hB_size.1 hB_size.2 (Nat.sub_le _ _)
  have hMul_A := hMu α hA_size
  have hMul_B := hMu (L-β) hB_size
  have hLi : k < α := by
    have hp : 0 < α := hl.1
    have h₂ : 2*k ≤ α := hl.2.1
    omega
  have hLeft := left_extreme_regression_average hd₀ hl.1 (cell_boundary_le_length _ _ _) hk hLi hkD hkh
    f hf' (cellIndex q) hC_A (by linarith only [hMul_A.2,hε₁])
  have hRight := right_extreme_regression_average hd₀ hBL hD hk hkh
    f hf' (cellIndex q) hC_B (by linarith only [hMul_B.2,hε₁]) hr'.2.2.2.2
  -- The finite extreme estimates are converted to the common gain below.
  have hShared (x : Fin L) (n : ℕ) (hnL : n ≤ L) (μ₀ : ε/4 ≤ p*n ∧ p*n ≤ ε)
      (P e : ℝ) (hP : 1/2 ≤ P) (he : 1/64 ≤ e)
      (hh : (p*n)*|c x| ≤ √(2*Real.pi)*
        ((expectation (slice L a.d) (cappedTest (hd.trans hn) h f)-expectation (slice L a.d) f)/(P*e))^(5/6:ℝ)*
        (momC 6*((p*n*(1-(n:ℝ)/L))^3+p*n*(1-(n:ℝ)/L)))^(1/6:ℝ)) :
      |c x| ≤ C*Y^(5/6:ℝ) := by
    have hYf : 0 ≤ expectation (slice L a.d) (cappedTest (hd.trans hn) h f)-expectation (slice L a.d) f := by
      apply sub_nonneg.mpr
      unfold expectation
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro X hX
      let x := X.orderEmbOfFin (mem_slice.mp hX)
      rw [cappedTest,dite_eq_left (mem_slice.mp hX)]
      have hh := capped_end_test_dominates (hd.trans hn) h x x.strictMono x x.strictMono
        (fun j => Nat.le_add_right _ _) f hf'
      rw [show univ.image x = X from image_orderEmbOfFin_univ _ _] at hh
      exact hh
    let μ := p*n
    let V := μ*(1-(n:ℝ)/L)
    have hC' : 0 < μ := (by positivity : 0 < ε/4).trans_le μ₀.1
    have hn' : (n:ℝ)/L ≤ 1 :=
      (div_le_one (by exact_mod_cast hL)).2 (by exact_mod_cast hnL)
    have hV : 0 ≤ V ∧ V ≤ 1 := by
      refine ⟨mul_nonneg hC'.le (sub_nonneg.mpr hn'),?_⟩
      exact (mul_le_of_le_one_right hC'.le (sub_le_self _ (by positivity))).trans
        (μ₀.2.trans (by linarith only [hε₁]))
    have hBound := extreme_regression_bound_scale hYf hC' hV hP he hh
    refine hBound.trans ?_
    have hDen : 0 < ε/4 := by positivity
    have hPay := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) hYf)
      (mul_le_mul_of_nonneg_left hYA (by norm_num : (0:ℝ) ≤ 128)) (by norm_num : (0:ℝ) ≤ 5/6)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPay (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (mul_nonneg (by norm_num) (momC_pos 6).le) _)) hC'.le).trans ?_
    have hPos : 0 ≤ √(2*Real.pi)*(128*Y)^(5/6:ℝ)*(2*momC 6)^(1/6:ℝ) := by
      have := momC_pos 6
      positivity
    refine (div_le_div_of_nonneg_left hPos hDen μ₀.1).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 128) hY]
    unfold C
    ring
  have hLeft' : |c x₀| ≤ C*Y^(5/6:ℝ) := by
    have hAtom : (1:ℝ)/2 ≤ naturalRankWeight L a.d α 0 :=
      (show (1:ℝ)/2 ≤ 1-p*α by linarith only [hMul_A.2,hε₁]).trans (prefix_rank_zero_mass hL hD.le
        (cell_boundary_le_length _ _ _))
    have hα : 0 < (α:ℝ) := by exact_mod_cast hl.1
    have hE : (1/64:ℝ) ≤ (k:ℝ)/α := hl.2.2.1.trans
      (div_le_div_of_nonneg_left (by positivity) hα (by linarith only [hα]))
    apply hShared x₀ α (cell_boundary_le_length _ _ _) hMul_A _ _ hAtom hE
    dsimp only at hLeft
    change p*α*|((∑ j ∈ A,c j)/(α:ℝ))| ≤ _ at hLeft
    rwa [hAc] at hLeft
  have hRight' : |c x₁| ≤ C*Y^(5/6:ℝ) := by
    have hAtom : (1:ℝ)/2 ≤ naturalRankWeight L a.d β a.d :=
      (show (1:ℝ)/2 ≤ 1-p*(L-β:ℕ) by linarith only [hMul_B.2,hε₁]).trans (suffix_rank_zero_mass hL hD.le hBL.le)
    apply hShared x₁ (L-β) (Nat.sub_le _ _) hMul_B _ _ hAtom hr'.2.2.1
    dsimp only at hRight
    change p*(L-β:ℕ)*|((∑ j ∈ B,c j)/((L-β:ℕ):ℝ))| ≤ _ at hRight
    rwa [hBc] at hRight
  have hPoint (x : Fin L) : |c x| ≤ C*Y^(5/6:ℝ) :=
    abs_le.mpr ⟨((abs_le.mp hLeft').1.trans (hReg.1 (show x₀ ≤ x from Nat.zero_le _))),
      (hReg.1 (show x ≤ x₁ from Nat.le_sub_one_of_lt x.isLt)).trans (abs_le.mp hRight').2⟩
  change maxAbs c ≤ C*Y^(5/6:ℝ)
  have hP' : 0 ≤ C*Y^(5/6:ℝ) := by positivity
  unfold maxAbs
  rw [← Real.coe_toNNReal _ hP']
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => Real.toNNReal_mono (hPoint x))

end Window.Location
