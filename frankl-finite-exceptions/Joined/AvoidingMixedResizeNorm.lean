module

public import Joined.AvoidingResizeComparison
public import Joined.ConditionalProductLift
public import Joined.ResizeIdealExact

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem mixed_lnorm_two {Ω : Type*} (S : Finset Ω) (g : Ω → ℝ) :
    lNorm S 2 g = Real.sqrt (𝔼 z ∈ S, (g z)^2) := by
  simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]

private theorem avoidance_population_marginal {n k l : ℕ} (hFit : k+l ≤ n)
    (F : Row n → ℝ) :
    (𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, F Y) = 𝔼 Y ∈ slice n l, F Y := by
  have h (X : Row n) : Xᶜ.powersetCard l = (slice n l).filter (Disjoint X) := by
    ext Y
    simp [slice,mem_powersetCard,subset_compl_iff_disjoint_left,disjoint_comm (a := X),and_comm]
  simp only [h]
  exact avoiding_field_tower_finite (univ : Row n) k l (by simpa using hFit) F

/-- On a product of two independent parts, the exact shrink of the
avoiding row in one part leaves only the growth defect in the other.
The stated bound is the actual rankwise conditional L² error. -/
theorem avoiding_mixed_resize_square_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (n m a b k l N d : ℕ), 0 < a →
      a ≤ 6*(k+1) → k+N ≤ 6*a → 5*(a+(k+N)) ≤ 4*n → K₀ ≤ a+(k+1) →
      d ≤ l → b+l ≤ m → ∀ F : Row n → Row m → ℝ,
    let E (U : Row n) (V : Row m) := 𝔼 A ∈ Uᶜ.powersetCard k, 𝔼 B ∈ Vᶜ.powersetCard l,
      𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), 𝔼 Z ∈ B.powersetCard d, F Y Z
    let I (U : Row n) (V : Row m) := 𝔼 Y ∈ Uᶜ.powersetCard (k+N),
      𝔼 Z ∈ Vᶜ.powersetCard d, F Y Z
    (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b, (E U V-I U V)^2) ≤
      ((N : ℝ)*C/((a : ℝ)+(k+1 : ℕ)))^2*
        (𝔼 Y ∈ slice n (k+N), 𝔼 Z ∈ slice m d, (F Y Z)^2) := by
  obtain ⟨K₀,C,hC,H⟩ := avoiding_growth_uniform_comparison
  refine ⟨K₀,C,hC,?_⟩
  intro n m a b k l N d ha hab hba hn hK₀ hdl hm F E I
  let op (f : Row n → ℝ) (U : Row n) :=
    (𝔼 A ∈ Uᶜ.powersetCard k, 𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), f Y)-
      avoidingRankMean (k+N) f U
  let L := (N : ℝ)*C/((a : ℝ)+(k+1 : ℕ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hOp (f : Row n → ℝ) :
      (𝔼 U ∈ slice n a, (op f U)^2) ≤ L^2*(𝔼 Y ∈ slice n (k+N), (f Y)^2) := by
    have H' := H n a k N ha hab hba hn hK₀ f
    rw [mixed_lnorm_two,mixed_lnorm_two,← mul_div_assoc] at H'
    change Real.sqrt (𝔼 U ∈ slice n a, (op f U)^2) ≤
      L*Real.sqrt (𝔼 Y ∈ slice n (k+N), (f Y)^2) at H'
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) H' 2
    rwa [Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _)),mul_pow,
      Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _))] at hSq
  have hLaw (V : Row m) (hV : V ∈ slice m b) (U : Row n) :
      E U V-I U V = 𝔼 Z ∈ Vᶜ.powersetCard d, op (fun Y => F Y Z) U := by
    have hFit : l ≤ Vᶜ.card := by
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hV).2]
      omega
    dsimp only [E,I,op]
    change _ = 𝔼 Z ∈ Vᶜ.powersetCard d,
      ((𝔼 A ∈ Uᶜ.powersetCard k, 𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), F Y Z)-
        (𝔼 Y ∈ Uᶜ.powersetCard (k+N), F Y Z))
    simp only [expect_sub_distrib]
    have h₁ (A : Row n) :
        (𝔼 B ∈ Vᶜ.powersetCard l, 𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·),
          𝔼 Z ∈ B.powersetCard d, F Y Z) =
          𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), 𝔼 Z ∈ Vᶜ.powersetCard d, F Y Z := by
      rw [expect_comm]
      exact expect_congr rfl fun Y _ => shrinking_population_tower Vᶜ hdl hFit (F Y)
    simp only [h₁]
    rw [expect_comm (Vᶜ.powersetCard d) (Uᶜ.powersetCard (k+N))]
    have h₂ (A : Row n) :
        (𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), 𝔼 Z ∈ Vᶜ.powersetCard d, F Y Z) =
          𝔼 Z ∈ Vᶜ.powersetCard d, 𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), F Y Z :=
      expect_comm _ _ _
    simp only [h₂]
    rw [expect_comm (Vᶜ.powersetCard d) (Uᶜ.powersetCard k)]
  have h := conditional_product_l2_lift (slice n a) (slice n (k+N)) (slice m b)
    (slice m d) (fun V => Vᶜ.powersetCard d) op L hL
    (avoidance_population_marginal (by omega)) hOp F
  refine (le_of_eq ?_).trans h
  apply expect_congr rfl
  intro U _
  apply expect_congr rfl
  intro V hV
  rw [hLaw V hV U]

end WindowRanks
