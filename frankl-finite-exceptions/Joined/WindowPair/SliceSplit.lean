module

public import Joined.WindowPair.SliceNorm

@[expose] public section

/-! The average over a disjoint set as a linear statistic plus a small rest, 17.2 (5). -/

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

universe u
variable {α : Type u} [DecidableEq α] {I : Finset α} {A B : ℕ}

theorem linear_mem (w : α → ℝ) : res I B (fun X => ∑ a ∈ X, w a) ∈ V I B 2 := by
  have h : res I B (fun X => ∑ a ∈ X, w a) = ∑ a ∈ I, w a • res I B (sub {a}) := by
    rw [← sum_congr rfl fun a _ => map_smul (res I B) (w a) (sub {a}),← map_sum]
    ext X
    change ∑ a ∈ X.1, w a = (∑ a ∈ I, w a • sub {a}) X.1
    rw [Finset.sum_apply]
    have hX := (mem_powersetCard.mp X.2).1
    simp only [Pi.smul_apply,smul_eq_mul,Last.Lev.sub,singleton_subset_iff,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hX]
  rw [h]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
    (sub_mem (singleton_subset_iff.mpr ha) (by simp))

/-- The linear part of `h`, when correlations with linear statistics are bounded by `q`. -/
theorem linear_part (hB : B < I.card) (hB₀ : 0 < B) {h : Finset α → ℝ} {q : ℝ}
    (hq : ∀ w : α → ℝ, (𝔼 X ∈ powersetCard B I, h X*∑ a ∈ X, w a)^2 ≤
      q*𝔼 X ∈ powersetCard B I, (∑ a ∈ X, w a)^2) (hq₀ : 0 ≤ q) :
    ∃ w : α → ℝ, ms I B (fun X => ∑ a ∈ X, w a) ≤ q ∧
      ms I B (h-fun X => ∑ a ∈ X, w a) ≤ ms I B h ∧
      ∀ w' : α → ℝ, 𝔼 X ∈ powersetCard B I, (h-fun X => ∑ a ∈ X, w a) X*∑ a ∈ X, w' a = 0 := by
  set K : ℝ := ((I.card.choose B : ℕ) : ℝ) with hK
  have hK₀ : 0 < K := by rw [hK]; exact_mod_cast Nat.choose_pos hB.le
  set x := res I B h with hx
  let y := (V I B 2).starProjection x
  have hy : y ∈ V I B 2 := Submodule.starProjection_apply_mem _ _
  obtain ⟨w,hw⟩ := mem_V_two hB₀ hy
  have hyw : y = res I B (fun X => ∑ a ∈ X, w a) := by ext X; exact hw X
  have horth (z) (hz : z ∈ V I B 2) : ⟪x-y,z⟫_ℝ = 0 := by
    have := Submodule.inner_starProjection_left_eq_right (V I B 2) x z
    rw [Submodule.starProjection_eq_self_iff.mpr hz] at this
    rw [inner_sub_left,this,sub_self]
  have hyy : ⟪x,y⟫_ℝ = ‖y‖^2 := by
    have := horth y hy
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at this
    linarith
  have hd : res I B (h-fun X => ∑ a ∈ X, w a) = x-y := by rw [map_sub,← hyw]
  refine ⟨w,?_,?_,fun w' => ?_⟩
  · rw [ms_eq,← hyw,← hK,div_le_iff₀ hK₀]
    have h₁ := hq w
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_powersetCard,← hK] at h₁
    have h₂ : ∑ X ∈ powersetCard B I, h X*∑ a ∈ X, w a = ‖y‖^2 := by
      rw [← hyy,hyw,hx,inner_res]
    have h₃ : ∑ X ∈ powersetCard B I, (∑ a ∈ X, w a)^2 = ‖y‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_rhs => rw [hyw,inner_res]
      simp only [sq]
    rw [h₂,h₃,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hK₀] at h₁
    rcases (sq_nonneg ‖y‖).eq_or_lt with h₄|h₄
    · rw [← h₄]; positivity
    · have h₅ : ‖y‖^2*(‖y‖^2*K) ≤ ‖y‖^2*(q*K*K) := by nlinarith
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_left h₅ h₄) hK₀
  · rw [ms_eq,ms_eq,hd]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : ‖x-y‖^2 = ‖x‖^2-‖y‖^2 := by rw [norm_sub_sq_real,hyy]; ring
    rw [this]; linarith [sq_nonneg ‖y‖]
  · rw [expect_eq_sum_div_card,← inner_res,hd,horth _ (linear_mem w'),zero_div]

theorem ms_dis_le (hAB : A+B ≤ I.card) (hA : A < I.card) (hB : B < I.card)
    (h : Finset α → ℝ) : ms I A (dis I B h) ≤ ms I B h := by
  rw [ms_dis hAB,ms_split]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (sq_nonneg _) ((tsq_le hAB hA hB).trans
    (pow_le_one₀ (disRate_nonneg _ _ _) (disRate_le_one hAB hA hB)))

/-- `E[h(Y)|X]` is a linear statistic of `X` with second moment `≤ q`, up to a rest with second
moment `≤ ρ²‖h‖²`. -/
theorem dis_split (hAB : A+B ≤ I.card) (hA : A < I.card) (hB : B < I.card) (hA₀ : 0 < A)
    (hB₀ : 0 < B) {h : Finset α → ℝ} {q : ℝ} (hq : ∀ w : α → ℝ,
      (𝔼 X ∈ powersetCard B I, h X*∑ a ∈ X, w a)^2 ≤
        q*𝔼 X ∈ powersetCard B I, (∑ a ∈ X, w a)^2) (hq₀ : 0 ≤ q) :
    ∃ (w : α → ℝ) (r : Finset α → ℝ),
      (∀ X ∈ powersetCard A I, dis I B h X = ∑ a ∈ X, w a+r X) ∧
      ms I A (fun X => ∑ a ∈ X, w a) ≤ q ∧ ms I A r ≤ disRate I.card A B^2*ms I B h := by
  obtain ⟨w₀,h₁,h₂,h₃⟩ := linear_part hB hB₀ hq hq₀
  have hm := D_mem hAB (linear_mem (I := I) (B := B) w₀)
  obtain ⟨w,hw⟩ := mem_V_two hA₀ hm
  have hw' (X) (hX : X ∈ powersetCard A I) :
      dis I B (fun X => ∑ a ∈ X, w₀ a) X = ∑ a ∈ X, w a := by
    rw [← hw ⟨X,hX⟩,D_res]; rfl
  refine ⟨w,dis I B (h-fun X => ∑ a ∈ X, w₀ a),fun X hX => ?_,?_,?_⟩
  · rw [← hw' X hX,map_sub,Pi.sub_apply]; ring
  · refine le_trans (le_of_eq ?_) ((ms_dis_le hAB hA hB _).trans h₁)
    exact expect_congr rfl fun X hX => by rw [hw' X hX]
  · refine (dis_linear hAB hA hB hB₀ (q := 0) (fun w' => ?_) le_rfl).trans ?_
    · rw [h₃ w']; simp
    · rw [zero_add]; exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

end WindowPair
