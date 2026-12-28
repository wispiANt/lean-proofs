module

public import Joined.Recover.LocalSliceTransfer
public import Joined.Recover.RankNestedExpectation

@[expose] public section

open Finset

namespace Window.Recover

/-- The rank-change estimate with either ordering of the two sample sizes. -/
theorem local_slice_rank_lipschitz_abs {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x) (F : ℝ → ℝ)
    (K : ℝ) (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    |expectation (slice n l) (fun A => F (∑ x ∈ A, w x)) -
      expectation (slice n k) (fun A => F (∑ x ∈ A, w x))| ≤
      |(l : ℝ)-k| *(K*(∑ x, w x)/n) := by
  rcases le_total k l with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),← Nat.cast_sub h]
    exact local_slice_rank_lipschitz h hl w hw F K hF
  · rw [abs_sub_comm (l : ℝ) k,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),← Nat.cast_sub h,
      abs_sub_comm]
    exact local_slice_rank_lipschitz h hk w hw F K hF

set_option maxHeartbeats 1450000 in
/-- Change rank in a bounded Lipschitz test of the weighted fluctuation,
paying the expected cost of changed labels on the two populations. -/
theorem rank_lipschitz_transfer {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hkl : k+l=a.d) (hK : b.K ≤ a.d)
    (hk : k ≤ b.m) (hKm : b.K ≤ b.m) (hl : l ≤ b.N) (hgN : b.g ≤ b.N)
    (φ : Fin b.m → ℝ) (ψ : Fin b.N → ℝ) (hφ : ∀ i, 0 ≤ φ i) (hψ : ∀ i, 0 ≤ ψ i)
    (Y : Row a.n → ℝ) (c : ℝ)
    (hY : ∀ A B, Y (splitRow hm A B) = (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+c)
    (F : ℝ → ℝ) (K : ℝ) (hK₀ : 0 ≤ K) (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    |expectation (b.rank ((k : ℤ)-b.K)) (fun X => F (Y X)) -
      expectation (b.rank 0) (fun X => F (Y X))| ≤
      |(k : ℝ)-b.K| *K*((∑ x, φ x)/b.m+(∑ x, ψ x)/b.N) := by
  classical
  let U (A : Row b.m) := ∑ x ∈ A, φ x
  let V (B : Row b.N) := ∑ x ∈ B, ψ x
  let Z (A : Row b.m) (B : Row b.N) := F (V B-U A+c)
  let C (i j : ℕ) := expectation (slice b.m i) (fun A => expectation (slice b.N j) (Z A))
  have hk₀ : b.K+b.g=a.d := by
    have h : b.g=a.d-b.K := rfl
    omega
  have hEq (i j : ℕ) (hij : i+j=a.d) :
      expectation (b.rank ((i : ℤ)-b.K)) (fun X => F (Y X))=C i j := by
    rw [rank_nested_expectation b hm i j hij]
    unfold C
    apply congrArg (expectation (slice b.m i))
    funext A
    apply congrArg (expectation (slice b.N j))
    funext B
    exact congrArg F (hY A B)
  rw [hEq k l hkl,← sub_self (b.K : ℤ),hEq b.K b.g hk₀]
  have hRight : |C k l-C k b.g| ≤ |(l : ℝ)-b.g| *(K*(∑ x, ψ x)/b.N) := by
    apply expect_abs_difference _ _ _ _
      (mul_nonneg (abs_nonneg _) (div_nonneg
        (mul_nonneg hK₀ (sum_nonneg fun i _ => hψ i)) (Nat.cast_nonneg _)))
    intro A _
    exact local_slice_rank_lipschitz_abs hgN hl ψ hψ (fun z => F (z-U A+c)) K
      (fun x y => (hF _ _).trans_eq (by rw [show x-U A+c-(y-U A+c)=x-y by ring]))
  have hLeft : |C k b.g-C b.K b.g| ≤ |(k : ℝ)-b.K| *(K*(∑ x, φ x)/b.m) := by
    let Q (z : ℝ) := expectation (slice b.N b.g) (fun B => F (V B-z+c))
    have hQ (x y : ℝ) : |Q x-Q y| ≤ K*|x-y| := by
      apply expect_abs_difference _ _ _ _ (by positivity)
      intro B _
      refine (hF _ _).trans_eq ?_
      rw [show V B-x+c-(V B-y+c)=-(x-y) by ring,abs_neg]
    exact local_slice_rank_lipschitz_abs hKm hk φ hφ Q K hQ
  have hAbs : |(l : ℝ)-b.g|=|(k : ℝ)-b.K| := by
    have he₁ : (k : ℝ)+l=a.d := by exact_mod_cast hkl
    have he₂ : (b.K : ℝ)+b.g=a.d := by exact_mod_cast hk₀
    rw [show (l : ℝ)-b.g = -((k : ℝ)-b.K) by linarith only [he₁,he₂],abs_neg]
  rw [hAbs] at hRight
  exact ((abs_sub_le (C k l) (C k b.g) (C b.K b.g)).trans (add_le_add hRight hLeft)).trans_eq (by ring)

end Window.Recover
