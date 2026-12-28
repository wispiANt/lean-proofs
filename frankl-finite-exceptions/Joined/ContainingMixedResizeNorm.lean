module

public import Joined.ConditionalProductLift
public import Joined.ContainingResizePath

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem contained_lnorm_two {Ω : Type*} (S : Finset Ω) (g : Ω → ℝ) :
    lNorm S 2 g = Real.sqrt (𝔼 z ∈ S, (g z)^2) := by
  simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]

/-- If an aggregate grows in one part and shrinks in the other, only
the shrinking part contributes an error to its containment law.
The bound uses the full normalized square norm of the aggregate test. -/
theorem containing_mixed_resize_square_bound {n m a b k l N : ℕ}
    (ha : a ≤ k) (hb : 0 < b) (hbl : b ≤ l)
    (hSparse : l+N+(l+N) ≤ m) (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hRatio : (b : ℝ)/l ≤ ρ) (F : Row n → Row m → ℝ) :
    let C := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j
    let E (U : Row n) (V : Row m) := 𝔼 A ∈ (slice n k).filter (U ⊆ ·),
      𝔼 B₀ ∈ (slice m (l+N)).filter (V ⊆ ·), 𝔼 B ∈ B₀.powersetCard l, F A B
    let I (U : Row n) (V : Row m) := 𝔼 A ∈ (slice n k).filter (U ⊆ ·),
      𝔼 B ∈ (slice m l).filter (V ⊆ ·), F A B
    (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b, (E U V-I U V)^2) ≤
      ((N : ℝ)*(3*C/((l : ℝ)+1)))^2*
        (𝔼 A ∈ slice n k, 𝔼 B ∈ slice m l, (F A B)^2) := by
  intro C E I
  let op (f : Row m → ℝ) (V : Row m) :=
    (𝔼 B₀ ∈ (slice m (l+N)).filter (V ⊆ ·), 𝔼 B ∈ B₀.powersetCard l, f B)-
      containingRankMean l f V
  let L := (N : ℝ)*(3*C/((l : ℝ)+1))
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hOp (f : Row m → ℝ) :
      (𝔼 V ∈ slice m b, (op f V)^2) ≤ L^2*(𝔼 B ∈ slice m l, (f B)^2) := by
    have H := containing_shrink_path_bound hb hbl hSparse (by omega) ρ hρ hRatio f
    dsimp only at H
    rw [contained_lnorm_two,contained_lnorm_two] at H
    change Real.sqrt (𝔼 V ∈ slice m b, (op f V)^2) ≤
      L*Real.sqrt (𝔼 B ∈ slice m l, (f B)^2) at H
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
    rwa [Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _)),mul_pow,
      Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _))] at hs
  have h := conditional_product_l2_lift (slice m b) (slice m l) (slice n a)
    (slice n k) (fun U => (slice n k).filter (U ⊆ ·)) op L hL
    (containing_field_tower_finite (univ : Row n) a k ha) hOp (fun B A => F A B)
  change _ ≤ L^2*_
  rw [expect_comm (slice n a) (slice m b),expect_comm (slice n k) (slice m l)]
  refine (le_of_eq ?_).trans h
  apply expect_congr rfl
  intro V _
  apply expect_congr rfl
  intro U _
  dsimp only [op,E,I]
  have hS : hiddenPartRows .contains l V = (slice m l).filter (V ⊆ ·) := by
    ext B
    simp only [hiddenPartRows,mem_filter]
  unfold containingRankMean
  rw [hS]
  change _ =  (𝔼 A ∈ (slice n k).filter (U ⊆ ·),
    ((𝔼 B₀ ∈ (slice m (l+N)).filter (V ⊆ ·), 𝔼 B ∈ B₀.powersetCard l, F A B)-
      (𝔼 B ∈ (slice m l).filter (V ⊆ ·), F A B)))^2
  rw [expect_sub_distrib]

end WindowRanks
