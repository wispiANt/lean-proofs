module

public import Joined.AvoidingResizePath
public import Joined.ContainingShrinkOperator

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

noncomputable def containingRankMean {n : ℕ} (k : ℕ) (F : Row n → ℝ) (X : Row n) : ℝ :=
  Last.Lev.realExpect (hiddenPartRows .contains k X) F

/-- A single shrink step costs at most a constant times the reciprocal
of the hidden rank, uniformly in the test and observed sparse row. -/
theorem containing_shrink_defect_norm {n k a : ℕ} (ha : 0 < a) (hak : a ≤ k)
    (hk : k < n) (hn : k+k ≤ n) (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hRatio : (a : ℝ)/k ≤ ρ) (F : Row n → ℝ) :
    let C := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j
    lNorm (slice n a) 2 (fun X =>
      containingRankMean (k+1) (dropOneMean F) X-containingRankMean k F X) ≤
      (3*C/((k : ℝ)+1))*lNorm (slice n k) 2 F := by
  intro C
  have hA : 0 < (a : ℝ) := by exact_mod_cast ha
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hFree : 0 < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  have hCoef : (a : ℝ)*(((n-a : ℕ) : ℝ)+1)/(((k : ℝ)+1)*(n-k : ℕ)) ≤
      3*a/((k : ℝ)+1) := by
    have hDen : 0 < ((k : ℝ)+1)*((n-k : ℕ) : ℝ) := mul_pos (by positivity) hFree
    have hDiff : (((n-a : ℕ) : ℝ)+1) ≤ 3*((n-k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ n),Nat.cast_sub hk.le]
      have h' : (k : ℝ)+(k : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [h',hN,hA]
    apply (div_le_div_iff₀ hDen (by positivity : 0 < (k : ℝ)+1)).mpr
    calc
      _ ≤ ((a : ℝ)*(3*((n-k : ℕ) : ℝ)))*((k : ℝ)+1) := by gcongr
      _ = _ := by ring
  let D := fun X : Row n => hiddenPartDeletionDrift .contains k F X
  let E := (a : ℝ)*(((n-a : ℕ) : ℝ)+1)/(((k : ℝ)+1)*(n-k : ℕ))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hDefect (X : Row n) (hX : X ∈ slice n a) :
      containingRankMean (k+1) (dropOneMean F) X-containingRankMean k F X = E*D X := by
    have hCard := (mem_powersetCard.mp hX).2
    have hComp : Xᶜ.card = n-a := by rw [card_compl,Fintype.card_fin,hCard]
    have H := containing_shrink_defect_drift X (hCard.trans_le hak) hk F
    rw [hCard,hComp] at H
    have hRows (j : ℕ) : hiddenPartRows .contains j X = (slice n j).filter (X ⊆ ·) := by
      ext Y
      simp only [hiddenPartRows,mem_filter]
    unfold containingRankMean
    rw [hRows,hRows]
    change (𝔼 B ∈ (slice n (k+1)).filter (X ⊆ ·), 𝔼 x ∈ B, F (B.erase x)) -
      (𝔼 A ∈ (slice n k).filter (X ⊆ ·), F A) = E*D X
    exact H
  have hS (S : Finset (Row n)) (g : Row n → ℝ) :
      lNorm S 2 g = Real.sqrt (𝔼 z ∈ S, (g z)^2) := by
    simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]
  rw [hS,hS]
  rw [expect_congr rfl (fun X hX => congrArg (fun t : ℝ => t^2) (hDefect X hX))]
  simp only [mul_pow,← mul_expect,Real.sqrt_mul (sq_nonneg E),Real.sqrt_sq hE]
  have hDrift := hidden_part_uniform_deletion_drift .contains ha (by omega : a+a ≤ n)
    hk.le ρ hρ ⟨hak,hRatio⟩ F
  change Real.sqrt (𝔼 X ∈ slice n a, (D X)^2) ≤
    (C/a)*Real.sqrt (𝔼 X ∈ slice n k, (F X)^2) at hDrift
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  calc
    _ ≤ E*((C/a)*Real.sqrt (𝔼 X ∈ slice n k, (F X)^2)) :=
      mul_le_mul_of_nonneg_left hDrift hE
    _ ≤ (3*a/((k : ℝ)+1))*((C/a)*Real.sqrt (𝔼 X ∈ slice n k, (F X)^2)) :=
      mul_le_mul_of_nonneg_right hCoef (by positivity)
    _ = _ := by field_simp <;> ring

end WindowRanks
