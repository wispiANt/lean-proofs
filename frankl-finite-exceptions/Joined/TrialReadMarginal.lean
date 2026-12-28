module

public import Joined.LastTools.Slice
public import Joined.TrialPermutationTestNorm
public import Joined.TrialReadCutoff

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialAtRank {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset α) (B : Finset β) (i : ℤ) (F : Finset α → Finset β → ℝ) :=
  LastTools.smean univ ((A.card : ℤ)+i).toNat fun x =>
    LastTools.smean univ ((B.card : ℤ)-i).toNat (F x)

theorem trial_read_marginal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (l h s t : ℤ) (hfit : TrialReadFits A B l h s t)
    (i : ℤ) (hi : i ∈ Icc l h) (F : Finset α → Finset β → ℝ) :
    (𝔼 p, F (trialRead A B front s t p i).1 (trialRead A B front s t p i).2) =
      trialAtRank A B i F := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hfit
  rw [mem_Icc] at hi
  let X := trialSegment α front s (A.card+i)
  let Y := trialSegment β front t (B.card-i)
  have hx : X.card = ((A.card : ℤ)+i).toNat := by
    have hh : (X.card : ℤ) = A.card+i :=
      trialSegment_size _ _ _ _ (by omega) (by omega) h₃
    omega
  have hy : Y.card = ((B.card : ℤ)-i).toNat := by
    have hh : (Y.card : ℤ) = B.card-i :=
      trialSegment_size _ _ _ _ (by omega) (by omega) h₆
    omega
  rw [← univ_product_univ,expect_product]
  unfold trialAtRank
  rw [← hx,← hy]
  exact trial_permuted_product_slice X Y F

end Window.Pairs
