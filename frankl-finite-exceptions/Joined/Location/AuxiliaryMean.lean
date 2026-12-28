module

public import Joined.Location.PrecisionMean
public import Joined.Location.RankTestMean

@[expose] public section

namespace Window.Location

open Finset

/-- The improved mean comparison only needs matching conditional means
on the central band. Missing rows contribute through the unreweighted
tail masses. -/
theorem auxiliary_mean_from_rank_discrepancy {a a' : Parameters} (b : Split a) (b' : Split a')
    (f : Test a.n) (g : Test a'.n) (S B : Finset ℤ) (hBS : B ⊆ S)
    (hS : ∀ X ∈ slice a'.n a'.d, b'.offset X ∈ S) (hd : a'.d ≤ a'.n)
    (hf : ∀ X ∈ slice a.n a.d, f X ∈ Set.Icc 0 1)
    (hg : ∀ X ∈ slice a'.n a'.d, g X ∈ Set.Icc 0 1)
    (hmatch : ∀ j ∈ B, rankTestMean b f j = rankTestMean b' g j)
    (I : ℤ → ℝ) (hI : ∀ j, I j ∈ Set.Icc 0 1)
    (hdom : 0 ≤ ∑ j ∈ S, b.W j*(rankTestMean b f j-I j))
    (A C : ℝ) (hA : 0 ≤ A)
    (hRatio : ∀ j ∈ B, |b.W j-b'.W j| ≤ b'.W j*(A+C*|(j:ℝ)|)) :
    (∑ j ∈ S, b'.W j*I j)-
      (A+C*(∑ j ∈ B, b'.W j*|(j:ℝ)| *|rankTestMean b' g j-I j|)+
        (∑ j ∈ S \ B, b.W j)+2*(∑ j ∈ S \ B, b'.W j)) ≤
      expectation (slice a'.n a'.d) g := by
  let E (j : ℤ) := rankTestMean b f j-I j
  let E' (j : ℤ) := rankTestMean b' g j-I j
  have hw (j : ℤ) : 0 ≤ b.W j := by unfold Split.W; positivity
  have hw' (j : ℤ) : 0 ≤ b'.W j := by unfold Split.W; positivity
  have hW : ∑ j ∈ B, b'.W j ≤ 1 := by
    rw [← rank_weight_sum b' S hS hd]
    exact sum_le_sum_of_subset_of_nonneg hBS (fun j _ _ => hw' j)
  have hE (j : ℤ) : |E j| ≤ 1 := by
    have h := rank_test_mean_range b f j hf
    exact abs_le.mpr ⟨by dsimp [E]; linarith only [h.1,(hI j).2],
      by dsimp [E]; linarith only [h.2,(hI j).1]⟩
  have hEeq (j : ℤ) (hj : j ∈ B) : E j = E' j := by simp only [E,E',hmatch j hj]
  have h := improved_mean_of_central_likelihood S B b.W b'.W E
    (fun j => (j:ℝ)) A C hBS hA (fun j _ => hw j) (fun j _ => hw' j)
    (fun j _ => hE j) hW hdom hRatio
  have hM := sum_congr (s₁ := B) (s₂ := B) rfl fun j hj => congrArg (fun z => b'.W j*|(j:ℝ)| *|z|) (hEeq j hj)
  rw [hM] at h
  have hDiff (j : ℤ) : E j-E' j ≤ 1 := by
    have h₁ := rank_test_mean_range b f j hf
    have h₂ := rank_test_mean_range b' g j hg
    dsimp [E,E']
    linarith only [h₁.2,h₂.1]
  have hGap : (∑ j ∈ S,b'.W j*E j)-(∑ j ∈ S,b'.W j*E' j) ≤ ∑ j ∈ S \ B,b'.W j := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    have hzero : ∑ j ∈ B,b'.W j*(E j-E' j) = 0 := sum_eq_zero fun j hj => by
      rw [hEeq j hj,sub_self,mul_zero]
    rw [← sum_sdiff hBS,hzero,add_zero]
    exact sum_le_sum fun j _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hDiff j) (hw' j)
  have hTest : ∑ j ∈ S,b'.W j*E' j =
      expectation (slice a'.n a'.d) g-∑ j ∈ S,b'.W j*I j := by
    simp only [E',mul_sub,sum_sub_distrib,rank_test_mean_total b' g S hS]
  rw [hTest] at hGap
  change _ ≤ _
  linarith only [h,hGap]

end Window.Location
