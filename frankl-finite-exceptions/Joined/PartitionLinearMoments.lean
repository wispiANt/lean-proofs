module

public import Joined.PartitionLinearRemainder
public import Joined.PartitionProductAssociation

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_linear_moments {V W : Finset ℕ} {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hv : k < V.card) (hw : l < W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1) :
    let L := partitionFirstOrder V W k l F
    partitionMean V W k l L = 0 ∧
      partitionMean V W k l (fun A B => F A B * L A B) =
        partitionMean V W k l (fun A B => L A B ^ 2) ∧
      partitionMean V W k l (fun A B => L A B ^ 2) ≤ partitionMean V W k l F := by
  let f := partitionFirstMarginal W l F
  let g := partitionSecondMarginal V k F
  let x := lin (coef V k f)
  let y := lin (coef W l g)
  have hx := avg_lin hv.le (coef_sum hk hv.le f)
  have hy := avg_lin hw.le (coef_sum hl hw.le g)
  change avg V k x = 0 at hx
  change avg W l y = 0 at hy
  have hcorx : partitionMean V W k l (fun A B => F A B * x A) = avg V k (fun A => x A ^ 2) := by
    simp only [partitionMean, avg_mul_right]
    change avg V k (fun A => f A * x A) = avg V k (fun A => x A ^ 2)
    simpa only [pow_two] using (avg_mul_lin hk hv f (coef_sum hk hv.le f))
  have hcory : partitionMean V W k l (fun A B => F A B * y B) = avg W l (fun B => y B ^ 2) := by
    simp only [partitionMean]
    rw [partition_average_commute V W k l (fun A B => F A B * y B)]
    simp only [avg_mul_right]
    change avg W l (fun B => g B * y B) = avg W l (fun B => y B ^ 2)
    simpa only [pow_two] using (avg_mul_lin hl hw g (coef_sum hl hw.le g))
  have hmul : partitionMean V W k l (fun A B => x A * y B) = 0 := by
    simp only [partitionMean, avg_mul_left, hy, mul_zero]
    simp [avg]
  have hsq : partitionMean V W k l (fun A B => (x A+y B)^2) =
      avg V k (fun A => x A^2) + avg W l (fun B => y B^2) := by
    have he : (fun A B => (x A + y B)^2) =
        fun A B => (x A^2 + y B^2) + 2*(x A*y B) := by funext A B; ring
    rw [he, partitionMean_add, partitionMean_mul, hmul, mul_zero, add_zero, partitionMean_add]
    simp only [partitionMean, avg_const hw.le, avg_const hv.le]
  have hcor : partitionMean V W k l (fun A B => F A B * (x A + y B)) =
      partitionMean V W k l (fun A B => (x A + y B)^2) := by
    simp only [mul_add, partitionMean_add, hcorx, hcory, hsq]
  have hnorm : partitionMean V W k l (fun A B => (x A + y B)^2) ≤ partitionMean V W k l F := by
    have h := partitionMean_nonneg (V := V) (W := W) (k := k) (l := l)
      (fun A B => sq_nonneg (F A B - (x A+y B)))
    have he : (fun A B => (F A B - (x A+y B))^2) = fun A B =>
        F A B^2 + (x A+y B)^2 - 2*(F A B * (x A+y B)) := by funext A B; ring
    rw [he, partitionMean_sub, partitionMean_add, partitionMean_mul, hcor] at h
    have hs := partitionMean_mono (V := V) (W := W) (k := k) (l := l)
      (fun A B => show F A B ^ 2 ≤ F A B by
        nlinarith [mul_nonneg (hF₀ A B) (sub_nonneg.mpr (hF₁ A B))])
    linarith
  refine ⟨?_,hcor,hnorm⟩
  change partitionMean V W k l (fun A B => x A + y B) = _
  simp only [partitionMean, avg_add, avg_const hv.le, avg_const hw.le, hx, hy, add_zero]

/-- The product first-order function moves in the same order as the
missing-row test. -/
theorem partition_linear_monotone {V W : Finset ℕ} {k l : ℕ} (hk : k < V.card) (hl : l < W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : PartitionIncreasing V W (fun A B => -F A B)) :
    PartitionIncreasing V W (fun A B => -partitionFirstOrder V W k l F A B) := by
  let f := partitionFirstMarginal W l F
  let g := partitionSecondMarginal V k F
  have hf : Inc V (fun A => -f A) := by
    intro A hA x hx y hy hyA hxy
    rw [← neg_le_neg_iff]
    simp only [neg_neg]
    exact avg_mono fun B _ _ => (neg_le_neg_iff.mp (hF.1 B A hA x hx y hy hyA hxy))
  have hg : Inc W (fun B => -g B) := by
    intro B hB x hx y hy hyB hxy
    rw [← neg_le_neg_iff]
    simp only [neg_neg]
    exact avg_mono fun A _ _ => (neg_le_neg_iff.mp (hF.2 A B hB x hx y hy hyB hxy))
  have hcoef (U : Finset ℕ) (r : ℕ) (H : Finset ℕ → ℝ) (hU : r < U.card)
      (hH : Inc U (fun A => -H A)) (A : Finset ℕ) (hA : A ⊆ U)
      (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ U) (hyA : y ∉ A) (hxy : x < y) :
      lin (coef U r H) (insert y (A.erase x)) ≤ lin (coef U r H) A := by
    have hdeg := deg_mono hH (hA hx) hy hxy (show r-1 < U.card by omega)
    have he (j : ℕ) : deg U r (fun A => -H A) j = -deg U r H j := by
      have he := avg_mul_left (V := U.erase j) (a := r-1) (f := fun A => H (insert j A)) (-1)
      simpa only [neg_one_mul, deg] using he
    change deg U r (fun A => -H A) x ≤ deg U r (fun A => -H A) y at hdeg
    rw [he,he,neg_le_neg_iff] at hdeg
    have hco : coef U r H y ≤ coef U r H x := by
      apply mul_le_mul_of_nonneg_left (sub_le_sub_right hdeg _)
      apply div_nonneg
      · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ U.card by omega))
      · exact sub_nonneg.mpr (by exact_mod_cast hU.le)
    unfold lin
    have hn : y ∉ A.erase x := fun h => hyA (mem_of_mem_erase h)
    rw [sum_insert hn]
    have hs := sum_erase_add _ (coef U r H) hx
    linarith
  refine ⟨?_,?_⟩
  · intro B A hA x hx y hy hny hxy
    have he := hcoef V k f hk hf A hA x hx y hy hny hxy
    dsimp only [partitionFirstOrder, f] at he ⊢
    linarith
  · intro A B hB x hx y hy hny hxy
    have he := hcoef W l g hl hg B hB x hx y hy hny hxy
    dsimp only [partitionFirstOrder, g] at he ⊢
    linarith

end WindowCompare
