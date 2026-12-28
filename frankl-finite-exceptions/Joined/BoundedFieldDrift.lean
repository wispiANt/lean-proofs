module

public import Joined.ActualHiddenDriftNorm
public import Joined.ActualHiddenForwardDriftNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem product_bounded_field_square_root {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (hF : ∀ X, |F.test X| ≤ 1)
    (hd : F.insideSize ≤ b.m) (he : F.outsideSize ≤ b.N) :
    Real.sqrt (𝔼 A ∈ slice b.m F.insideSize, 𝔼 B ∈ slice b.N F.outsideSize,
      (F.test (rankPairRow b hm (A,B)))^2) ≤ 1 := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num,?_⟩
  have hI : (slice b.m F.insideSize).Nonempty := powersetCard_nonempty.mpr (by simpa using hd)
  have hO : (slice b.N F.outsideSize).Nonempty := powersetCard_nonempty.mpr (by simpa using he)
  norm_num only [one_pow]
  have h (A : Row b.m) (B : Row b.N) :
      (F.test (rankPairRow b hm (A,B)))^2 ≤ (1 : ℝ) := by
    rw [← sq_abs (F.test (rankPairRow b hm (A,B))),← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF _) _
  calc
    _ ≤ 𝔼 A ∈ slice b.m F.insideSize, 𝔼 B ∈ slice b.N F.outsideSize, (1 : ℝ) :=
      expect_le_expect (fun A _ => expect_le_expect (fun B _ => h A B))
    _ = _ := by rw [expect_const hO,expect_const hI]

end WindowRanks
