module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory
open scoped Interval

namespace WindowRanks

/-- The inverse weight sum for the discrete Hölder argument. -/
theorem merger_inverse_power_sum (N : ℕ) (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v < 1) :
    (∑ i ∈ range N, ((i : ℝ)+1)^(-v)) ≤ ((N : ℝ)+1)^(1-v)/(1-v) := by
  let g (x : ℝ) := (max 1 (x+1))^(-v)
  have hMax (x : ℝ) : 0 < max 1 (x+1) := zero_lt_one.trans_le (le_max_left _ _)
  have hCont : Continuous g :=
    (continuous_const.max (continuous_id.add continuous_const)).rpow_const
      (fun x => Or.inl (hMax x).ne')
  have hAnti : Antitone g := by
    intro x y hxy
    exact Real.rpow_le_rpow_of_nonpos (hMax x)
      (max_le_max_left _ (add_le_add hxy (le_refl _))) (neg_nonpos.mpr hv₀)
  have hEq (x : ℝ) (hx : 0 ≤ x) : g x = (x+1)^(-v) := by
    dsimp [g]
    rw [max_eq_right (by linarith only [hx])]
  have hBound : (∑ i ∈ range N, g ((i : ℝ)+1)) ≤ ∫ x in (0 : ℝ)..(N : ℝ), g x := by
    have hSplit := intervalIntegral.sum_integral_adjacent_intervals (n := N) (μ := volume)
      (f := g) (a := fun i : ℕ => (i : ℝ)) (fun _ _ => hCont.intervalIntegrable _ _)
    norm_num only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at hSplit
    rw [← hSplit]
    apply sum_le_sum
    intro i _
    have hI : (i : ℝ) ≤ (i : ℝ)+1 := by linarith
    have H := intervalIntegral.integral_mono_on (μ := volume) hI
      (intervalIntegrable_const (c := g ((i : ℝ)+1))) (hCont.intervalIntegrable _ _)
      (fun x hx => hAnti hx.2)
    rw [intervalIntegral.integral_const,
      show (i : ℝ)+1-(i : ℝ)=1 by ring,one_smul] at H
    exact H
  have hIntegral : (∫ x in (0 : ℝ)..(N : ℝ), g x) =
      (((N : ℝ)+1)^(1-v)-1)/(1-v) := by
    rw [intervalIntegral.integral_congr (g := fun x => (x+1)^(-v)) (fun x hx => by
      rw [Set.uIcc_of_le (Nat.cast_nonneg (α := ℝ) N)] at hx
      exact hEq x hx.1)]
    rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x^(-v)) 1, zero_add]
    rw [integral_rpow (Or.inl (by linarith : -1 < -v)),Real.one_rpow,
      show -v+1 = 1-v by ring]
  have hG (i : ℕ) : ((i : ℝ)+1)^(-v) = g (i : ℝ) := (hEq _ (by positivity)).symm
  simp only [hG]
  have hDiff := sum_range_sub (fun i : ℕ => g (i : ℝ)) N
  simp only [sum_sub_distrib,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hDiff
  have hg₀ : g 0 = 1 := by simp [g]
  have hgN : 0 ≤ g (N : ℝ) := Real.rpow_nonneg (hMax _).le _
  rw [hIntegral,sub_div] at hBound
  have hOne : (1 : ℝ) ≤ 1/(1-v) :=
    (le_div_iff₀ (by linarith only [hv₁] : 0 < 1-v)).mpr (by linarith only [hv₀])
  linarith only [hBound,hDiff,hg₀,hgN,hOne]

/-- A bounded offset clip gives the positive weight budget for the
other Hölder factor. -/
theorem merger_positive_weight_sum (lo hi : ℤ) (μ u : ℝ)
    (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ (hi : ℝ)) (hu : 1 ≤ u) :
    (∑ i ∈ Icc lo hi, (1+|(i : ℝ)-μ|)^(u-1)) ≤ (1+(hi : ℝ)-lo)^u := by
  let W := 1+(hi : ℝ)-lo
  have hW : 0 < W := by unfold W; linarith
  have hCast : (↑((Icc lo hi).card) : ℝ) = W := by
    have h : 0 ≤ hi+1-lo := by exact_mod_cast
      (show 0 ≤ (hi : ℝ)+1-lo by linarith only [hlo,hhi])
    rw [Int.card_Icc]
    have hh := Int.toNat_of_nonneg h
    have he : (↑((hi+1-lo).toNat) : ℝ) = (hi : ℝ)+1-lo := by exact_mod_cast hh
    rw [he]
    unfold W
    ring
  have hTerm (i : ℤ) (hi' : i ∈ Icc lo hi) : 1+|(i : ℝ)-μ| ≤ W := by
    have hL : (lo : ℝ) ≤ (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi').1
    have hR : (i : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (mem_Icc.mp hi').2
    have H : |(i : ℝ)-μ| ≤ (hi : ℝ)-lo := abs_le.mpr
      ⟨by linarith only [hL,hhi], by linarith only [hR,hlo]⟩
    unfold W
    linarith only [H]
  calc
    _ ≤ ∑ _ ∈ Icc lo hi, W^(u-1) := sum_le_sum fun i hi' =>
      Real.rpow_le_rpow (by positivity) (hTerm i hi') (sub_nonneg.mpr hu)
    _ = W^(1 : ℝ) * W^(u-1) := by
      rw [sum_const,nsmul_eq_mul,hCast,Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hW,show 1+(u-1)=u by ring]

/-- Both halves of an integer clip fit the inverse-power budget.
The center lies in the clip because it is an expectation of the
clipped cutoff. -/
theorem merger_inverse_weight_sum (lo hi : ℤ) (μ v : ℝ)
    (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ (hi : ℝ)) (hv₀ : 0 ≤ v) (hv₁ : v < 1) :
    (∑ i ∈ Icc lo hi, (1+|(i : ℝ)-μ|)^(-v)) ≤
      2*(2+(hi : ℝ)-lo)^(1-v)/(1-v) := by
  classical
  let m := ⌊μ⌋
  let N := (hi+1-lo).toNat
  let S := Icc lo hi
  let F (i : ℤ) := (1+|(i : ℝ)-μ|)^(-v)
  let H (j : ℕ) := ((j : ℝ)+1)^(-v)
  have hm₀ : lo ≤ m := Int.le_floor.mpr hlo
  have hm₁ : m ≤ hi := by exact_mod_cast ((Int.floor_le μ).trans hhi)
  have hmμ : (m : ℝ) ≤ μ := Int.floor_le μ
  have hμm : μ < (m : ℝ)+1 := Int.lt_floor_add_one μ
  have hArm (T : Finset ℤ) (idx : ℤ → ℕ)
      (hIdx : ∀ i ∈ T, idx i ∈ range N)
      (hInj : Set.InjOn idx ↑T)
      (hWeight : ∀ i ∈ T, F i ≤ H (idx i)) :
      (∑ i ∈ T, F i) ≤ ∑ j ∈ range N, H j := by
    refine (sum_le_sum hWeight).trans ?_
    rw [← sum_image (fun i hi j hj h => hInj hi hj h)]
    exact sum_le_sum_of_subset_of_nonneg
      (by rintro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact hIdx i hi)
      (by intro j _ _; unfold H; positivity)
  have hLeft : (∑ i ∈ S.filter (fun i => i ≤ m), F i) ≤ ∑ j ∈ range N, H j := by
    apply hArm _ (fun i => (m-i).toNat)
    · intro i hiMem
      have hL := (mem_Icc.mp (mem_filter.mp hiMem).1).1
      apply mem_range.mpr
      change (m-i).toNat < (hi+1-lo).toNat
      exact (Int.toNat_lt_toNat (by omega : 0 < hi+1-lo)).mpr (by omega)
    · intro i hi j hj hij
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      have H' := congrArg Int.ofNat hij
      change (((m-i).toNat : ℕ) : ℤ) = (((m-j).toNat : ℕ) : ℤ) at H'
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ m-i), Int.toNat_of_nonneg (by omega : 0 ≤ m-j)] at H'
      omega
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      have hI : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi'
      have hCast : (↑((m-i).toNat) : ℝ) = (m : ℝ)-i := by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m-i))
      dsimp [F,H]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hv₀)
      rw [hCast,abs_of_nonpos (sub_nonpos.mpr (hI.trans hmμ))]
      linarith only [hmμ]
  have hRight : (∑ i ∈ S.filter (fun i => ¬i ≤ m), F i) ≤ ∑ j ∈ range N, H j := by
    apply hArm _ (fun i => (i-(m+1)).toNat)
    · intro i hiMem
      have hR := (mem_Icc.mp (mem_filter.mp hiMem).1).2
      apply mem_range.mpr
      change (i-(m+1)).toNat < (hi+1-lo).toNat
      exact (Int.toNat_lt_toNat (by omega : 0 < hi+1-lo)).mpr (by omega)
    · intro i hi j hj hij
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      have H' := congrArg Int.ofNat hij
      change (((i-(m+1)).toNat : ℕ) : ℤ) = (((j-(m+1)).toNat : ℕ) : ℤ) at H'
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ i-(m+1)),
        Int.toNat_of_nonneg (by omega : 0 ≤ j-(m+1))] at H'
      omega
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      have hI : (m : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast (show m+1 ≤ i by omega)
      have hCast : (↑((i-(m+1)).toNat) : ℝ) = (i : ℝ)-((m : ℝ)+1) := by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ i-(m+1)))
      dsimp [F,H]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hv₀)
      rw [hCast,abs_of_nonneg (sub_nonneg.mpr (hμm.le.trans hI))]
      linarith only [hμm]
  have hN : (N : ℝ)+1 = 2+(hi : ℝ)-lo := by
    have H' : (N : ℝ) = (hi : ℝ)+1-lo := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ hi+1-lo))
    rw [H']
    ring
  change (∑ i ∈ S, F i) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ m)]
  have hSum := add_le_add hLeft hRight
  have hb := merger_inverse_power_sum N v hv₀ hv₁
  rw [hN] at hb
  change (∑ j ∈ range N, H j) ≤ _ at hb
  rw [mul_div_assoc]
  linarith only [hSum,hb]

end WindowRanks
