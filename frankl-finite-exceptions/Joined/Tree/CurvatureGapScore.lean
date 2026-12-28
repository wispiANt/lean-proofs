module

public import Joined.FrozenSplitVarianceLaw
public import Joined.Tree.CurvatureActualCellBudgets

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- For the missing outside label the linear Taylor term is governed
by the mean on the unused cell. Its second moment is the population
square mean. The joint weight can depend on both observed rows. -/
theorem curvature_gapped_score_budget {n k l : ℕ} (hn : k+l < n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0)
    (W : Row n → Row n → ℝ) (L : ℝ) (hL : 0 ≤ L) (hW : ∀ X Y, |W X Y| ≤ L) :
    let S := (∑ x,(c x)^2)/(n : ℝ)
    |𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, 𝔼 t ∈ (X∪Y)ᶜ, W X Y*c t| ≤
        L*Real.sqrt (S/(n-(k+l) : ℕ)) ∧
    (𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, 𝔼 t ∈ (X∪Y)ᶜ, (c t)^2) = S := by
  intro S
  have hu (A : Row n) (hA : A ∈ slice n (k+l)) (X : Row n) (hx : X ∈ A.powersetCard k) :
      X ∪ (A \ X) = A := union_sdiff_of_subset (mem_powersetCard.mp hx).1
  have hN (A : Row n) (hA : A ∈ slice n (k+l)) : (A.powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hA).2]; omega)
  obtain ⟨hSq,hMeans⟩ := curvature_complement_cell_budget hn c hc
  have hs : (𝔼 A ∈ slice n (k+l), (𝔼 x ∈ Aᶜ,c x)^2) ≤ S/(n-(k+l) : ℕ) := by
    refine hMeans.trans_eq ?_
    dsimp only [S]
    ring
  constructor
  · rw [disjoint_union_disintegration (fun X Y => 𝔼 t ∈ (X∪Y)ᶜ, W X Y*c t)]
    refine (abs_expect_le ..).trans ?_
    calc
      _ ≤ 𝔼 A ∈ slice n (k+l), L*|𝔼 t ∈ Aᶜ,c t| := by
        refine expect_le_expect fun A hA => (abs_expect_le ..).trans ?_
        rw [← expect_const (hN A hA) (L*|𝔼 t ∈ Aᶜ,c t|)]
        refine expect_le_expect fun X hX => ?_
        rw [hu A hA X hX,← mul_expect,abs_mul]
        exact mul_le_mul_of_nonneg_right (hW X (A \ X)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_expect]
        apply mul_le_mul_of_nonneg_left _ hL
        have h := expect_mul_sq_le_sq_mul_sq (slice n (k+l))
          (fun A => |𝔼 x ∈ Aᶜ,c x|) (fun _ => (1 : ℝ))
        have hn₀ : (slice n (k+l)).Nonempty := powersetCard_nonempty.mpr (by simpa using hn.le)
        simp only [mul_one,one_pow,sq_abs,expect_const hn₀] at h
        have hpos : 0 ≤ S/(n-(k+l) : ℕ) := by dsimp only [S]; positivity
        exact (Real.le_sqrt (expect_nonneg fun _ _ => abs_nonneg _) hpos).mpr (h.trans hs)
  · rw [disjoint_union_disintegration (fun X Y => 𝔼 t ∈ (X∪Y)ᶜ,(c t)^2)]
    refine (expect_congr rfl (fun A hA => ?_)).trans hSq
    rw [expect_congr rfl (fun X hX => by rw [hu A hA X hX]),expect_const (hN A hA)]

end WindowTree
