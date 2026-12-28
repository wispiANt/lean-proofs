module

public import Joined.WindowMerge.DisjointTripleMoment
public import Joined.WindowMerge.OrderedDisjointReservoir

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The disjoint cubic-kernel covariance bound in the uniform ordered
population law used for sampling marked triples. -/
theorem ordered_disjoint_triple_covariance {O Λ : Type*}
    [Fintype O] [Fintype Λ] [DecidableEq O] [DecidableEq Λ]
    [Nonempty ((Fin 3 ⊕ (Fin 3 ⊕ O)) ≃ Λ)]
    (f : Finset Λ → ℝ) (hN : 6 ≤ Fintype.card Λ)
    (hf : ∑ S ∈ (univ : Finset Λ).powersetCard 3, f S = 0) :
    let H := (univ : Finset Λ).powersetCard 3
    let D := (Fintype.card Λ-3).choose 3
    (𝔼 e : (Fin 3 ⊕ (Fin 3 ⊕ O)) ≃ Λ,
      f (univ.image (e ∘ Sum.inl))*f (univ.image (e ∘ Sum.inr ∘ Sum.inl))) ≤
      ((3*((Fintype.card Λ:ℝ)-2))/(D:ℝ))*((∑ S ∈ H, (f S)^2)/(H.card:ℝ)) := by
  intro H D
  let U : Finset Λ := univ
  have hp := ordered_disjoint_reservoir_pairing (A := Fin 3) (B := Fin 3) (O := O) f f
  simp only [Fintype.card_fin] at hp
  rw [hp, show realExpect _ _ = 𝔼 S ∈ H, f S*dis U 3 f S by rfl, expect_eq_sum_div_card]
  have hd (S : Finset Λ) (hS : S ∈ H) :
      dis U 3 f S = (∑ T ∈ H, if Disjoint S T then f T else 0)/(D:ℝ) := by
    have hset : (H.filter (Disjoint S)) = (U \ S).powersetCard 3 := by
      ext T
      simp only [H, U, mem_filter, mem_powersetCard, subset_sdiff]
      tauto
    rw [dis_apply, expect_eq_sum_div_card, ← hset, sum_filter]
    have hcard := disjoint_triple_partner_count U S (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS).2
    rw [show (H.filter (Disjoint S)).card = D from hcard]
  have heq : (∑ S ∈ H, f S*dis U 3 f S)/(H.card:ℝ) =
      (∑ S ∈ H, ∑ T ∈ H, if Disjoint S T then f S*f T else 0)/((H.card:ℝ)*D) := by
    have he (S : Finset Λ) (hS : S ∈ H) :
        f S*dis U 3 f S = (∑ T ∈ H, if Disjoint S T then f S*f T else 0)/(D:ℝ) := by
      rw [hd S hS, ← mul_div_assoc, mul_sum]
      simp only [mul_ite, mul_zero]
    rw [sum_congr rfl he, ← sum_div, div_div, mul_comm (D:ℝ)]
  rw [heq]
  simpa only [U, card_univ] using
    (disjoint_triple_covariance_bound U f (by simpa only [U, card_univ] using hN) hf)

end
end WindowMerge
