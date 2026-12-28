module

public import Joined.ChainStepWitness

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- On independent choices of a position and a remaining order,
orthogonality to the central membership bit cancels the mean
residual difference between the two position classes. -/
theorem insertion_coefficient_gap {P Ω : Type*} [Fintype P] [Fintype Ω] [DecidableEq P]
    (early : Finset P) (hA : early.Nonempty) (hB : (earlyᶜ).Nonempty)
    (hΩ : (univ : Finset Ω).Nonempty)
    (T Z : P → Ω → ℝ) (μ c slope low high : ℝ) (hSlope : 0 < slope)
    (hMean : (∑ p, ∑ o, (T p o-μ-Z p o)) = 0)
    (hBit : (∑ p ∈ early, ∑ o, (T p o-μ-Z p o)) = 0)
    (hT : ∀ p ∈ early, ∀ q ∈ earlyᶜ, ∀ o, low ≤ T p o-T q o ∧ T p o-T q o ≤ high)
    (hZ : ∀ p ∈ early, ∀ q ∈ earlyᶜ, ∑ o, (Z p o-Z q o) =
      (Fintype.card Ω : ℝ)*slope*c) :
    low ≤ slope*c ∧ slope*c ≤ high := by
  classical
  let late := earlyᶜ
  let Q := early ×ˢ late
  let R (p : P) (o : Ω) := T p o-μ-Z p o
  let C : ℝ := Fintype.card Ω
  have hc : 0 < C := by
    have H := hΩ.card_pos
    rw [card_univ] at H
    change (0 : ℝ) < (Fintype.card Ω : ℝ)
    exact_mod_cast H
  have hQ : Q.Nonempty := by
    obtain ⟨p,hp⟩ := hA
    obtain ⟨q,hq⟩ := hB
    exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩⟩
  change (∑ p ∈ early, ∑ o, R p o) = 0 at hBit
  change (∑ p, ∑ o, R p o) = 0 at hMean
  have hLate : (∑ p ∈ late, ∑ o, R p o) = 0 := by
    have H := sum_add_sum_compl early (fun p => ∑ o, R p o)
    change (∑ p ∈ early, ∑ o, R p o)+(∑ p ∈ late, ∑ o, R p o) = ∑ p, ∑ o, R p o at H
    linarith only [H,hBit,hMean]
  have hRes : (∑ x ∈ Q, ∑ o, (R x.1 o-R x.2 o)) = 0 := by
    simp_rw [sum_sub_distrib]
    rw [show Q = early ×ˢ late from rfl,sum_product,sum_product_right]
    rw [show (∑ x ∈ early, ∑ _ ∈ late, ∑ o, R x o) = late.card * (∑ x ∈ early, ∑ o, R x o) by
      simp only [sum_const,nsmul_eq_mul,mul_sum]]
    rw [show (∑ x ∈ late, ∑ _ ∈ early, ∑ o, R x o) = early.card * (∑ x ∈ late, ∑ o, R x o) by
      simp only [sum_const,nsmul_eq_mul,mul_sum]]
    simp only [hBit,hLate,mul_zero,sub_zero]
  have hId : (∑ x ∈ Q, ∑ o, (T x.1 o-T x.2 o)) = (Q.card : ℝ)*C*(slope*c) := by
    have he (x : P × P) (hx : x ∈ Q) :
        (∑ o, (T x.1 o-T x.2 o)) =
          (∑ o, (R x.1 o-R x.2 o))+C*slope*c := by
      obtain ⟨hp,hq⟩ := mem_product.mp hx
      rw [← hZ _ hp _ hq,← sum_add_distrib]
      apply sum_congr rfl
      intro o _
      dsimp [R]
      ring
    rw [sum_congr rfl he,sum_add_distrib,hRes,zero_add,sum_const,nsmul_eq_mul]
    ring
  have hL : (Q.card : ℝ)*C*low ≤ ∑ x ∈ Q, ∑ o, (T x.1 o-T x.2 o) := by
    rw [show (Q.card : ℝ)*C*low = ∑ _ ∈ Q, ∑ _ : Ω, low by
      simp only [sum_const,nsmul_eq_mul,card_univ,C]; ring]
    refine sum_le_sum fun x hx => sum_le_sum fun o _ => ?_
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact (hT _ hp _ hq o).1
  have hU : (∑ x ∈ Q, ∑ o, (T x.1 o-T x.2 o)) ≤ (Q.card : ℝ)*C*high := by
    rw [show (Q.card : ℝ)*C*high = ∑ _ ∈ Q, ∑ _ : Ω, high by
      simp only [sum_const,nsmul_eq_mul,card_univ,C]; ring]
    refine sum_le_sum fun x hx => sum_le_sum fun o _ => ?_
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact (hT _ hp _ hq o).2
  have hQ₀ : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  rw [hId] at hL hU
  exact ⟨le_of_mul_le_mul_left hL (mul_pos hQ₀ hc),le_of_mul_le_mul_left hU (mul_pos hQ₀ hc)⟩

end WindowRanks
