module

public import Joined.Tree.ClippedRankRecurrence

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The actual clipped mean has the lower bound used in the bounded
first-clip argument. The loss is the omitted positive mass and the
finite rank-weight drift over the two bands. -/
theorem actual_clipped_leaf_lower (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : Admissible a D) (hshift : Shifted D) (hsize : (block a K).card ≤ D.card)
    (L M J q : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    let v := Split.pure a K
    ∀ hm : v.m ≤ a.n, v.K ≤ a.d →
      M ≤ v.K → L ≤ v.g → v.K+L ≤ v.m → v.g+M ≤ v.N →
      (∀ i ∈ range L, v.W (i+1 : ℕ)/v.W 0 ≤ 1+H*(((i+1 : ℕ) : ℝ))) →
      (∀ i ∈ range M, 1-H*(i : ℝ) ≤ v.W (-(i : ℤ))/v.W 0) →
      -(v.upper D L/v.W 0+H*((L : ℝ)^2+(M : ℝ)^2)) ≤
        𝔼 π, ((clippedOrderData v hm D L M J q).clippedCutoff 1 π : ℝ) := by
  intro v hm hK hM hL hI hO hweightP hweightN
  have hW := actual_central_rank_weight_pos v hm hK (by omega) (by omega)
  have hb := actual_clipped_rank_balance a K D hD hsize L M M le_rfl hM hW hL
  have hnon : 0 ≤ ∑ i ∈ Icc M M, (v.W (-(i : ℤ))/v.W 0)*v.reject D i := by
    exact sum_nonneg fun _ _ => by unfold Split.W Split.reject; positivity
  have hp (i : ℕ) : v.p D (i+1 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    unfold Split.p
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_left) (by positivity)⟩
  have hn (i : ℕ) : v.reject D i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold Split.reject
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast card_le_card sdiff_subset) (by positivity)⟩
  have hP :
      (∑ i ∈ range L, (v.W (i+1 : ℕ)/v.W 0)*v.p D (i+1 : ℕ)) ≤
      (∑ i ∈ range L, v.p D (i+1 : ℕ)) + H*(L : ℝ)^2 := by
    calc
      _ ≤ ∑ i ∈ range L, (v.p D (i+1 : ℕ)+H*(L : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : (((i+1 : ℕ) : ℝ)) ≤ L := by exact_mod_cast (show i+1 ≤ L from mem_range.mp hi)
        have h₁ := mul_le_mul_of_nonneg_right (hweightP i hi) (hp i).1
        have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hi' hH) (hp i).2 (hp i).1
          (show 0 ≤ H*(L : ℝ) by positivity)
        nlinarith only [h₁,h₂]
      _ = _ := by simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]; ring
  have hN :
      (∑ i ∈ range M, v.reject D i)-H*(M : ℝ)^2 ≤
      ∑ i ∈ range M, (v.W (-(i : ℤ))/v.W 0)*v.reject D i := by
    calc
      _ = ∑ i ∈ range M, (v.reject D i-H*(M : ℝ)) := by
        simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hi' : (i : ℝ) ≤ M := by exact_mod_cast (mem_range.mp hi).le
        have h₁ := mul_le_mul_of_nonneg_right (hweightN i hi) (hn i).1
        have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hi' hH) (hn i).2 (hn i).1
          (show 0 ≤ H*(M : ℝ) by positivity)
        nlinarith only [h₁,h₂]
  rw [split_clipped_leaf_mean v hm hK D hD hshift L M J q hM hL hI hO]
  linarith only [hb,hnon,hP,hN]

end WindowTree
