module

public import Joined.ConditionalRegularity
public import Joined.EntropyEvent

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

/-- Choose a target union that satisfies both completion regularity
thresholds. The two complement draws have different sizes on the right
when one is the link of the protected label. -/
theorem choose_regular_protected_union {m n k l b c d : ℕ}
    (hk : k+b ≤ m) (hc : l+c ≤ n) (hd : l+d ≤ n)
    (G D₀ D₁ : Finset (RowPair m n)) (B δ₀ δ₁ : ℝ)
    (hG : G ⊆ productSlice m n k l) (hne : G.Nonempty) (hB : 0 ≤ B)
    (hCost : -Real.log ((G.card : ℝ) / (productSlice m n k l).card) ≤ B)
    (h₀ : density (productSlice m n b c) (· ∉ D₀) +
      2*Real.sqrt (max ((b : ℝ)/(m-k : ℕ)) ((c : ℝ)/(n-l : ℕ))*
        ((B+1)/(1/2)-Real.log (1/2))) < δ₀)
    (h₁ : density (productSlice m n b d) (· ∉ D₁) +
      2*Real.sqrt (max ((b : ℝ)/(m-k : ℕ)) ((d : ℝ)/(n-l : ℕ))*
        ((B+1)/(1/2)-Real.log (1/2))) < δ₁) :
    ∃ X ∈ G,
      density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D₀) < δ₀ ∧
      density ((productSlice m n b d).filter (PartDisjoint X)) (· ∉ D₁) < δ₁ := by
  classical
  let S := productSlice m n k l
  let p (X : RowPair m n) : ℝ := if X ∈ G then (G.card : ℝ)⁻¹ else 0
  have hp : IsFiniteLaw S p := by
    refine ⟨fun X hX => by unfold p; split_ifs <;> positivity,?_⟩
    unfold p
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hG,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hne.card_ne_zero)
  have hCp : cost S p ≤ B := (cost_uniform_event hG hne).trans_le hCost
  have hbad₀ := complement_bad_mass_lt hk hc p hp D₀ B (1/2) δ₀ hB hCp
    (by norm_num) h₀
  have hbad₁ := complement_bad_mass_lt hk hd p hp D₁ B (1/2) δ₁ hB hCp
    (by norm_num) h₁
  by_contra! H
  have hsum : (∑ X ∈ S, p X) ≤
      (∑ X ∈ S.filter (fun X => δ₀ ≤
        density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D₀)), p X) +
      (∑ X ∈ S.filter (fun X => δ₁ ≤
        density ((productSlice m n b d).filter (PartDisjoint X)) (· ∉ D₁)), p X) := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro X hX
    by_cases hGX : X ∈ G
    · have h := H X hGX
      by_cases h₀' : δ₀ ≤ density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D₀)
      · simp only [h₀', if_true]
        split_ifs <;> linarith only [hp.1 X hX]
      · have h₁' := h (lt_of_not_ge h₀')
        simp [h₀',h₁']
    · simp [p,hGX]
  linarith only [hsum,hp.2,hbad₀,hbad₁]

end WindowRanks
