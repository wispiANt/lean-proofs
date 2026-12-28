module

public import Joined.Tree.ActualDeletedProjection
public import Joined.Tree.DeletedActualRankLinear

@[expose] public section

open Finset LastTools Window
open scoped BigOperators

namespace WindowTree

private theorem centered_slice_score_square_le {α : Type*} [DecidableEq α]
    (A : Finset α) (k : ℕ) (hk : 0 < k) (hkA : k ≤ A.card)
    (c : α → ℝ) (hc : ∑ x ∈ A, c x = 0) :
    smean A k (fun X => (∑ x ∈ X,c x)^2) ≤ (k : ℝ)/A.card*(∑ x ∈ A,(c x)^2) := by
  by_cases hA : 1 < A.card
  · have hC : (0 : ℝ) < (A.card : ℝ)-1 := by exact_mod_cast (show 0 < (A.card : ℤ)-1 by omega)
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h₂ : (k : ℝ) ≤ A.card := by exact_mod_cast hkA
    have h := (conditional_slice_score_moments A k hkA c).2
    simp only [hc,zero_div,mul_zero,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    rw [h,show (k : ℝ)*(A.card-k)/(A.card*(A.card-1)) =
      ((k : ℝ)/A.card)*(((A.card : ℝ)-k)/(A.card-1)) by rw [mul_div_mul_comm]]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hC).mpr (by linarith only [h₁]))
  · have he : A.card = k := by omega
    rw [← he]
    simp only [smean,powersetCard_self,expect_singleton,hc,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

private theorem centered_surviving_score_budget {α : Type*} [DecidableEq α]
    (A I : Finset α) (hA : A ⊆ I) (hkA : 0 < A.card)
    (k : ℕ) (c : α → ℝ)
    (h : (k : ℝ)/I.card*(∑ x ∈ I, (c x)^2) ≤ 1) :
    let z x := ((A.card : ℝ)/I.card)*(c x-(∑ y ∈ A,c y)/(A.card : ℝ))
    (∑ x ∈ A, z x) = 0 ∧ (k : ℝ)/A.card*(∑ x ∈ A, (z x)^2) ≤ 1 := by
  intro z
  let μ := (∑ x ∈ A,c x)/(A.card : ℝ)
  have hI : 0 < I.card := hkA.trans_le (card_le_card hA)
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hkA
  have hi : (0 : ℝ) < I.card := by exact_mod_cast hI
  have hc : μ*(A.card : ℝ) = ∑ x ∈ A,c x := div_mul_cancel₀ _ ha.ne'
  have hz : ∑ x ∈ A, (c x-μ) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ μ,hc,sub_self]
  have hsq : (∑ x ∈ A, (c x-μ)^2) ≤ ∑ x ∈ I, (c x)^2 := by
    simp_rw [show ∀ x, (c x-μ)^2 = (c x)^2-(2*μ)*c x+μ^2 from fun x => by ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← hc]
    have hsum := sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => sq_nonneg (c x))
    nlinarith only [hsum,mul_nonneg ha.le (sq_nonneg μ)]
  constructor
  · change (∑ x ∈ A, ((A.card : ℝ)/I.card)*(c x-μ)) = 0
    rw [← mul_sum,hz,mul_zero]
  · change (k : ℝ)/A.card*(∑ x ∈ A, (((A.card : ℝ)/I.card)*(c x-μ))^2) ≤ _
    simp only [mul_pow,← mul_sum]
    rw [show (k : ℝ)/A.card*(((A.card : ℝ)/I.card)^2*(∑ x ∈ A,(c x-μ)^2)) =
      ((A.card : ℝ)/I.card)*((k : ℝ)/I.card*(∑ x ∈ A,(c x-μ)^2)) by field_simp]
    have hratio : (A.card : ℝ)/I.card ≤ 1 := (div_le_one hi).mpr (by exact_mod_cast card_le_card hA)
    have hBound := (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (k : ℝ)/I.card)).trans h
    exact (mul_le_mul_of_nonneg_left hBound (by positivity)).trans (by simpa only [mul_one] using hratio)

set_option maxHeartbeats 950000 in
/-- The original rank projection has the power 5/8 from the reduced
link estimate, with an explicit square-root error for the lost
rejection density. Both actual part normalizations are retained. -/
theorem actual_original_rank_linear {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F)
    (hK : v.K ≤ a.d) (hg : 0 < v.g) (hr : 1000 ≤ a.r)
    (hlo : a.r*v.K ≤ v.m) (hhi : v.m ≤ 2*a.r*v.K)
    (j : ℕ) (hj : 1 ≤ j) (hjK : 2*j ≤ v.K)
    (hroom : 2*(v.g+j) ≤ v.N) (hsmall : 8000*v.reject F (j-1) ≤ 1) :
    let I := initialSegment a.n v.m
    let D := initialSegment a.n (a.r/500)
    let A := I \ D
    let B := Iᶜ
    let k := v.K-j
    let l := v.g+j
    let δ := (𝔼 XY ∈ I.powersetCard k ×ˢ B.powersetCard l, if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0)-
      (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l, if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0)
    ∀ (c b : Fin a.n → ℝ), (∑ u ∈ I, c u) = 0 → (∑ w ∈ B, b w) = 0 →
      (k : ℝ)/I.card*(∑ u ∈ I, (c u)^2) ≤ 1 →
      (l : ℝ)/B.card*(∑ w ∈ B, (b w)^2) ≤ 1 →
    |𝔼 XY ∈ I.powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (∑ u ∈ XY.1, c u)+(∑ w ∈ XY.2, b w) else 0| ≤
      2*Real.sqrt 20*(8000*v.reject F (j-1))^(5/8 : ℝ)+Real.sqrt (2*δ) := by
  intro I D A B k l δ c b hc hb hcV hbV
  have hk : 0 < k := by dsimp [k]; omega
  have hl : 0 < l := by dsimp [l]; omega
  have hd : a.r/500 ≤ v.m := (Nat.div_le_self _ _).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < v.K)).trans hlo)
  have hDI : D ⊆ I := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le hd⟩
  have hAD : Disjoint A D := disjoint_sdiff.symm
  have hUnion : A∪D = I := sdiff_union_of_subset hDI
  have hA : A.card = v.m-a.r/500 := by
    rw [card_sdiff_of_subset hDI,card_initialSegment hm,card_initialSegment (hd.trans hm)]
  have hkA : k ≤ A.card := by
    have h₁ : 2*v.K ≤ a.r*v.K := Nat.mul_le_mul_right _ (by omega)
    have h₂ : a.r ≤ a.r*v.K := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [k]
    rw [hA]
    omega
  have hlB : l ≤ B.card := by
    have hB : B.card = v.N := by simp only [B,I,card_compl,Fintype.card_fin,card_initialSegment hm,Split.N]
    rw [hB]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hroom
  have hsep (x : Fin a.n) (hx : x ∈ D) (y : Fin a.n) (hy : y ∈ A) : x < y := by
    have h₁ := (mem_filter.mp hx).2
    have h₂ : ¬y.val < a.r/500 := fun he => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact h₁.trans_le (not_lt.mp h₂)
  let x (u : Fin a.n) := ((A.card : ℝ)/I.card)*(c u-(∑ y ∈ A,c y)/(A.card : ℝ))
  obtain ⟨hx,hxV⟩ := centered_surviving_score_budget A I sdiff_subset (hk.trans_le hkA) k c hcV
  have hred := actual_deleted_rank_linear v hm F hF hshift hK hg hr hlo hhi j hj hjK hroom hsmall x b hx hb hxV hbV
  have hvar₁ : smean I k (fun X => (∑ x ∈ X, c x)^2) ≤ 1 :=
    (centered_slice_score_square_le I k hk (hkA.trans (card_le_card sdiff_subset)) c hc).trans hcV
  have hvar₂ : smean B l (fun X => (∑ x ∈ X, b x)^2) ≤ 1 :=
    (centered_slice_score_square_le B l hl hlB b hb).trans hbV
  have hvar : (𝔼 W ∈ B.powersetCard l, 𝔼 X ∈ I.powersetCard k,
      ((∑ u ∈ X,c u)+(∑ u ∈ W,b u))^2) ≤ 2 := by
    have hZ : (𝔼 X ∈ I.powersetCard k, ∑ x ∈ X,c x) = 0 := by
      change smean I k (fun X => ∑ x ∈ X,c x) = 0
      rw [smean_linear (hkA.trans (card_le_card sdiff_subset)),hc,mul_zero]
    have hI : (I.powersetCard k).Nonempty := powersetCard_nonempty.mpr (hkA.trans (card_le_card sdiff_subset))
    have hB : (B.powersetCard l).Nonempty := powersetCard_nonempty.mpr hlB
    simp_rw [show ∀ X W, ((∑ u ∈ X,c u)+(∑ u ∈ W,b u))^2 =
      (∑ u ∈ X,c u)^2+(2*(∑ u ∈ W,b u))*(∑ u ∈ X,c u)+(∑ u ∈ W,b u)^2 from fun X W => by ring]
    simp only [expect_add_distrib,← mul_expect,hZ,mul_zero,add_zero,expect_const hI,expect_const hB]
    exact (add_le_add hvar₁ hvar₂).trans_eq (by norm_num)
  have hshift' (W : Row a.n) (hW : W ∈ B.powersetCard l) (T : Row a.n) (hT : T ⊆ A∪D)
      (x : Fin a.n) (hx : x ∈ T) (y : Fin a.n) (hy : y ∈ (A∪D) \ T) (hxy : x < y)
      (hpass : T∪W ∈ F) : insert y (T.erase x)∪W ∈ F := by
    have hxd : x ∉ W := by
      rw [hUnion] at hT
      exact fun h => mem_compl.mp ((mem_powersetCard.mp hW).1 h) (hT hx)
    have hyd : y ∉ W := by
      rw [hUnion] at hy
      exact fun h => mem_compl.mp ((mem_powersetCard.mp hW).1 h) (mem_sdiff.mp hy).1
    have h := hshift (T∪W) x y hpass (mem_union_left _ hx)
      (by simp only [mem_union,not_or]; exact ⟨(mem_sdiff.mp hy).2,hyd⟩) hxy
    simpa only [rightShift,erase_union_distrib,erase_eq_of_notMem hxd,insert_union] using h
  have hδ : δ =
      (𝔼 W ∈ B.powersetCard l, 𝔼 X ∈ I.powersetCard k, if X∪W ∉ F then (1 : ℝ) else 0) -
      (𝔼 W ∈ B.powersetCard l, 𝔼 X ∈ A.powersetCard k, if X∪W ∉ F then (1 : ℝ) else 0) := by
    change (_ - _) = _
    rw [expect_product,expect_product]
    exact congrArg₂ (· - ·) (expect_comm ..) (expect_comm ..)
  rw [expect_product,expect_comm] at hred ⊢
  have hvariance : (𝔼 W ∈ B.powersetCard l, 𝔼 X ∈ (A∪D).powersetCard k,
      ((∑ u ∈ X,c u)+(∑ u ∈ W,b u))^2) ≤ 2 := by
    rw [hUnion]
    exact hvar
  have hzero : (∑ u ∈ A,c u)+(∑ u ∈ D,c u) = 0 := by
    rw [← sum_union hAD,hUnion,hc]
  have h := actual_deleted_projection_transfer A D hAD k hk hkA hsep (B.powersetCard l)
    (fun W X => X∪W ∈ F) hshift' c (fun W => ∑ x ∈ W,b x)
    hzero 2 (2*Real.sqrt 20*(8000*v.reject F (j-1))^(5/8 : ℝ)) hvariance ?_
  · rw [hUnion] at h
    dsimp only at h
    rw [hδ]
    exact h
  · change |𝔼 W ∈ B.powersetCard l, 𝔼 Y ∈ A.powersetCard k,
      if Y∪W ∉ F then ((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ Y, (c x-(∑ y ∈ A,c y)/(A.card : ℝ)))+
        (∑ x ∈ W,b x) else 0| ≤ _
    have he : (A.card : ℝ)+(D.card : ℝ) = I.card := by
      exact_mod_cast ((card_union_of_disjoint hAD).symm.trans (congrArg card hUnion))
    rw [he]
    simp only [x,mul_sum]
    exact hred

end WindowTree
