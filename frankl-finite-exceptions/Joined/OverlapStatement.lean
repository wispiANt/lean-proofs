module

public import Joined.OverlapFullProduct
public import Joined.OverlapTwo
public import Joined.Window.Statements

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace WindowSlices

private noncomputable def supportWeight {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α) : ℝ :=
  if x ∈ S then 1 / (S.card : ℝ) else 0

private theorem support_weight_nonneg {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α) : 0 ≤ supportWeight S x := by
  unfold supportWeight
  split_ifs <;> positivity

private theorem support_weight_sum {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) :
    ∑ x, supportWeight S x * f x = Window.expectation S f := by
  unfold supportWeight Window.expectation
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, ← mul_sum, one_div, ← div_eq_inv_mul]
  congr 2
  ext x
  simp

private theorem rank_weight_support (m k : ℕ) :
    uniformRankWeight m k = supportWeight (Window.slice m k) := by
  funext X
  simp [uniformRankWeight, supportWeight, Window.slice, mem_powersetCard, card_powersetCard]

private theorem product_support_weight {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (z : α × β) :
    supportWeight (S ×ˢ T) z = supportWeight S z.1 * supportWeight T z.2 := by
  by_cases hs : z.1 ∈ S <;> by_cases ht : z.2 ∈ T <;>
    simp [supportWeight, hs, ht, card_product, Nat.cast_mul, mul_comm]

private theorem lnorm_support {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (p : ℝ) (f : α → ℝ) :
    weightedPNorm (supportWeight S) p f = Window.lNorm S p f := by
  unfold weightedPNorm Window.lNorm
  rw [support_weight_sum]

private theorem overlap_zero_dis {m k : ℕ} (X : Finset (Fin m)) :
    rowOverlapSlice k 0 X = (univ \ X).powersetCard k := by
  ext Y
  simp [rowOverlapSlice, mem_powersetCard, Finset.subset_sdiff, Finset.disjoint_iff_inter_eq_empty,
    inter_comm X Y,and_comm]

private theorem overlap_pnorm_two {m k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k ≤ 6*l) (hlk : l ≤ 6*k) (hsize : 5*(k+l) ≤ 4*m)
    (f : Finset (Fin m) → ℝ) :
    weightedPNorm (uniformRankWeight m k) 2 (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      (1000000 / ((k : ℝ)+l)) * weightedPNorm (uniformRankWeight m l) 2 f := by
  have h₀ : (k : ℝ) + l ≤ (4/5 : ℝ) * (univ : Finset (Fin m)).card := by
    have h : (5 : ℝ) * ((k : ℝ)+l) ≤ 4 * (m : ℝ) := by exact_mod_cast hsize
    simpa [Fintype.card_fin] using (show (k : ℝ) + l ≤ (4/5 : ℝ) * (m : ℝ) by linarith)
  have h := overlap_operator_two (I := (univ : Finset (Fin m))) hk hl h₀
    (by exact_mod_cast hkl) (by exact_mod_cast hlk) f
  rw [ms_apply,ms_apply] at h
  simp_rw [Last.Lev.one_apply,dis_apply,← overlap_zero_dis] at h
  change (𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, _) ≤ _ at h
  rw [← uniform_rank_sum, ← uniform_rank_sum] at h
  let A (X : Finset (Fin m)) :=
    (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)
  let U := ∑ X, uniformRankWeight m k X * (A X)^2
  let V := ∑ Y, uniformRankWeight m l Y * (f Y)^2
  let C : ℝ := 1000000 / ((k : ℝ)+l)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 < (k : ℝ)+l := by positivity
  have hC' : (200 / ((k : ℝ)+l)) ≤ C := by
    exact div_le_div_of_nonneg_right (by norm_num) hD.le
  have hU : 0 ≤ U := sum_nonneg fun X _ => mul_nonneg
    (by unfold uniformRankWeight; split_ifs <;> positivity) (sq_nonneg _)
  have hV : 0 ≤ V := sum_nonneg fun X _ => mul_nonneg
    (by unfold uniformRankWeight; split_ifs <;> positivity) (sq_nonneg _)
  have hb : U ≤ C^2 * V := h.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC' 2) hV)
  unfold weightedPNorm
  simp only [Real.rpow_two, sq_abs]
  change U^(1/(2:ℝ)) ≤ C * V^(1/(2:ℝ))
  refine (Real.rpow_le_rpow hU hb (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hV, ← Real.rpow_natCast C,
    ← Real.rpow_mul hC]
  norm_num

/-- Both exponents in the corrected statement of §2.9. -/
theorem overlap_operator_target : Window.Stmt_2_9 := by
  classical
  refine ⟨7000, 256/127, 1000000, by norm_num, by norm_num, ?_⟩
  intro m k l hk hl hkl hlk hsize hsum p hp
  have hp' : p = 2 ∨ p = 256/127 := by simpa using hp
  have hp₁ : 1 ≤ p := by rcases hp' with hp' | hp' <;> rw [hp'] <;> norm_num
  let C : ℝ := 1000000 / ((k : ℝ)+l)
  have hC : 0 ≤ C := by unfold C; positivity
  have hg (f : Finset (Fin m) → ℝ) :
      weightedPNorm (uniformRankWeight m k) p (fun X =>
        (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      C * weightedPNorm (uniformRankWeight m l) p f := by
    rcases hp' with h | h
    · rw [h]
      exact overlap_pnorm_two hk hl hkl hlk hsize f
    · rw [h]
      exact overlap_pnorm_gain hkl hlk hsize hsum f
  constructor
  · intro f
    have h := hg f
    rw [rank_weight_support,rank_weight_support,lnorm_support,lnorm_support] at h
    simpa only [Window.expectation, Window.overlapSlice, Window.slice, rowOverlapSlice,
      expect_eq_sum_div_card,C] using h
  · intro u v S T M hM f
    obtain ⟨hS,hT,hpos,hrow,hcol⟩ := hM
    let P (x : Fin u) (y : Fin v) := if x ∈ S ∧ y ∈ T then M x y else 0
    have hP (x y) : 0 ≤ P x y := by
      unfold P
      split_ifs with h
      · exact hpos x h.1 y h.2
      · exact le_rfl
    have hProw (x) : ∑ y, P x y ≤ 1 := by
      by_cases hx : x ∈ S
      · simpa [P,hx,← sum_filter] using (hrow x hx).le
      · simp [P,hx]
    have hPcol (y) : ∑ x, supportWeight S x * P x y ≤ supportWeight T y := by
      by_cases hy : y ∈ T
      · rw [support_weight_sum]
        suffices Window.expectation S (fun x => P x y) = Window.expectation S (fun x => M x y) by
          rw [this,hcol y hy]
          simp [supportWeight,hy]
        unfold Window.expectation
        congr 1
        exact sum_congr rfl fun x hx => by simp [P,hx,hy]
      · simp [P,hy,supportWeight]
    have h := overlap_pnorm_gain_product hp₁ hC hg (supportWeight S) (supportWeight T)
      (support_weight_nonneg S) (support_weight_nonneg T) P hP hProw hPcol f
    simp_rw [rank_weight_support, ← product_support_weight, lnorm_support] at h
    refine le_trans ?_ h
    apply le_of_eq
    unfold Window.lNorm Window.expectation
    congr 2
    refine sum_congr rfl fun z hz => ?_
    have hzS : z.2 ∈ S := (mem_product.mp hz).2
    simp only [P, hzS, true_and, ite_mul, zero_mul, ← sum_filter]
    have he (j : ℕ) : (𝔼 Y ∈ rowOverlapSlice l j z.1, ∑ y ∈ T, M z.2 y * f (Y,y)) =
        ∑ y ∈ T, M z.2 y * (𝔼 Y ∈ rowOverlapSlice l j z.1, f (Y,y)) := by
      rw [expect_sum_comm]
      exact sum_congr rfl fun y _ => (mul_expect _ _ _).symm
    simp only [Window.overlapSlice,Window.slice,← expect_eq_sum_div_card]
    apply congrArg (fun x : ℝ => |x|^p)
    rw [show (univ : Finset (Fin v)).filter (· ∈ T) = T by ext y; simp]
    change (𝔼 Y ∈ rowOverlapSlice l 1 z.1, ∑ y ∈ T, M z.2 y * f (Y,y)) -
      (𝔼 Y ∈ rowOverlapSlice l 0 z.1, ∑ y ∈ T, M z.2 y * f (Y,y)) = _
    rw [he,he,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring

end WindowSlices
