module

public import Joined.FiniteHistoryAverage
public import Joined.HiddenPartTower

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Centering a statistic on a uniform finite history fiber gives
zero conditional sum and spends at most its original square budget. -/
theorem uniform_history_centered_sums {Ω H : Type*} [Fintype Ω]
    (F : Ω → ℝ) (h : Ω → H) (y : H) :
    let S := univ.filter (fun x => h x = y)
    let μ := 𝔼 x ∈ S, F x
    (∑ x ∈ S, (F x-μ)) = 0 ∧
      (∑ x ∈ S, (F x-μ)^2) ≤ ∑ x ∈ S, (F x)^2 := by
  classical
  intro S μ
  by_cases hS : S.Nonempty
  · have hCard : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
    have hMean : (S.card : ℝ)*μ = ∑ x ∈ S, F x := by
      unfold μ
      rw [expect_eq_sum_div_card]
      field_simp
    constructor
    · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hMean,sub_self]
    · have hPoly (x : Ω) : (F x-μ)^2 = (F x)^2-(2*μ)*F x+μ^2 := by ring
      simp only [hPoly,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      have hE : (S.card : ℝ)*μ^2 = μ*(∑ x ∈ S, F x) := by
        rw [← hMean]
        ring
      have hNonneg : 0 ≤ μ*(∑ x ∈ S, F x) := by
        rw [← hMean]
        exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg μ) |>.trans_eq (by ring)
      rw [hE]
      linarith only [hNonneg]
  · simp [not_nonempty_iff_eq_empty.mp hS]

open Classical in
/-- Conditional centering is predictable and preserves a pointwise
conditional second-moment budget on every active history. -/
theorem uniform_history_centered_variance {Ω H : Type*} [Fintype Ω]
    (F : Ω → ℝ) (h : Ω → H) (good : H → Prop)
    (η : ℝ) (hη : 0 ≤ η)
    (hRaw : ∀ x, good (h x) → finiteHistoryAverage (fun _ => 1)
      (fun z => (F z)^2) h x ≤ η) :
    let D (x : Ω) := F x-finiteHistoryAverage (fun _ => 1) F h x
    (∀ y, (∑ x ∈ univ.filter (fun x => h x = y), D x) = 0) ∧
    ∀ y, good y →
      (∑ x ∈ univ.filter (fun x => h x = y), (D x)^2) ≤
        η*((univ.filter (fun x => h x = y)).card : ℝ) := by
  classical
  intro D
  have hD (y : H) (x : Ω) (hx : h x = y) : D x = F x-(𝔼 z ∈ univ.filter (fun z => h z = y), F z) := by
    unfold D
    rw [finite_history_unweighted_expect]
    congr 1
    exact expect_congr (by ext z; simp [hx]) fun _ _ => rfl
  constructor
  · intro y
    rw [sum_congr rfl (fun x hx => hD y x (mem_filter.mp hx).2)]
    exact (uniform_history_centered_sums F h y).1
  · intro y hy
    let S := univ.filter (fun x => h x = y)
    rw [sum_congr rfl (fun x hx => congrArg (fun t : ℝ => t^2) (hD y x (mem_filter.mp hx).2))]
    refine (uniform_history_centered_sums F h y).2.trans ?_
    by_cases hS : S.Nonempty
    · obtain ⟨x,hx⟩ := hS
      have he := (mem_filter.mp hx).2
      have hr := hRaw x (he.symm ▸ hy)
      rw [finite_history_unweighted_expect] at hr
      have hr' : (𝔼 z ∈ S, (F z)^2) ≤ η := (le_of_eq
        (expect_congr (by ext z; simp [S,he]) fun _ _ => rfl)).trans hr
      rw [expect_eq_sum_div_card] at hr'
      exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨x,hx⟩))).mp hr'
    · change (∑ x ∈ S, (F x)^2) ≤ η*(S.card : ℝ)
      simp only [not_nonempty_iff_eq_empty.mp hS,sum_empty,card_empty,Nat.cast_zero,mul_zero,le_refl]

end WindowRanks
