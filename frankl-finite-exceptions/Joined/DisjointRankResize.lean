module

public import Joined.AvoidingMixedResizeNorm
public import Joined.DisjointRankMean

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The covariance change from privately growing one part and
shrinking the other is bounded uniformly against an observed test. -/
theorem disjoint_rank_growth_product_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (n m a b k l N d : ℕ), 0 < a →
      a ≤ 6*(k+1) → k+N ≤ 6*a → 5*(a+(k+N)) ≤ 4*n →
      K₀ ≤ a+(k+1) → d ≤ l → b+l ≤ m →
    ∀ (F G : Row n → Row m → ℝ),
      (∀ U V, |F U V| ≤ 1) → (∀ X Y, |G X Y| ≤ 1) →
    let E := disjointRankMean a b k l (fun U V A B =>
      F U V*(𝔼 X ∈ (slice n (k+N)).filter (A ⊆ ·),
        𝔼 Y ∈ B.powersetCard d, G X Y))
    let I := disjointRankMean a b (k+N) d (fun U V X Y => F U V*G X Y)
    |E-I| ≤ (N : ℝ)*C/((a : ℝ)+(k+1 : ℕ)) := by
  obtain ⟨K₀,C,hC,H⟩ := avoiding_mixed_resize_square_bound
  refine ⟨K₀,C,hC,?_⟩
  intro n m a b k l N d ha hab hba hn hK₀ hdl hm F G hF hG E I
  let S := slice n a ×ˢ slice m b
  let P (U : Row n) (V : Row m) :=
    𝔼 A ∈ Uᶜ.powersetCard k, 𝔼 B ∈ Vᶜ.powersetCard l,
      𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), 𝔼 Z ∈ B.powersetCard d, G Y Z
  let Q (U : Row n) (V : Row m) :=
    𝔼 Y ∈ Uᶜ.powersetCard (k+N), 𝔼 Z ∈ Vᶜ.powersetCard d, G Y Z
  let Δ (o : Row n × Row m) := P o.1 o.2-Q o.1 o.2
  let c := (N : ℝ)*C/((a : ℝ)+(k+1 : ℕ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hG' : (𝔼 Y ∈ slice n (k+N), 𝔼 Z ∈ slice m d, (G Y Z)^2) ≤ 1 := by
    rw [← expect_product (slice n (k+N)) (slice m d) (fun o => (G o.1 o.2)^2)]
    by_cases h : (slice n (k+N) ×ˢ slice m d).Nonempty
    · rw [← expect_const h (1 : ℝ)]
      exact expect_le_expect fun o _ => by
        simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg (G o.1 o.2)) (hG o.1 o.2) 2
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hΔ : (𝔼 o ∈ S, (Δ o)^2) ≤ c^2 := by
    rw [expect_product]
    exact (H n m a b k l N d ha hab hba hn hK₀ hdl hm G).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hG' (sq_nonneg c))
  have hDiff : E-I = 𝔼 o ∈ S, F o.1 o.2*Δ o := by
    unfold E I disjointRankMean
    change (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b, 𝔼 A ∈ Uᶜ.powersetCard k,
      𝔼 B ∈ Vᶜ.powersetCard l, F U V*(𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·),
        𝔼 Z ∈ B.powersetCard d, G Y Z))-
        (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b, 𝔼 Y ∈ Uᶜ.powersetCard (k+N),
          𝔼 Z ∈ Vᶜ.powersetCard d, F U V*G Y Z) = _
    rw [expect_product]
    simp only [← mul_expect,← expect_sub_distrib,P,Q,Δ,mul_sub]
  rw [hDiff]
  by_cases hS : S.Nonempty
  · have h₁ : |𝔼 o ∈ S, F o.1 o.2*Δ o| ≤ 𝔼 o ∈ S, |Δ o| :=
      (abs_expect_le _ _).trans (expect_le_expect fun o _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hF o.1 o.2))
    have h₂ := expect_mul_sq_le_sq_mul_sq S (fun o => |Δ o|) (fun _ => 1)
    simp only [mul_one,one_pow,expect_const hS,sq_abs] at h₂
    exact h₁.trans ((sq_le_sq₀ (expect_nonneg (fun _ _ => abs_nonneg _)) hc).mp (h₂.trans hΔ))
  · simpa only [not_nonempty_iff_eq_empty.mp hS,expect_empty,abs_zero] using hc

end WindowRanks
