module

public import Joined.Tree.CurvatureLabelConditionalLaws

@[expose] public section

open Finset WindowSlices LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 750000 in
/-- The shared-label derivative term can be averaged on the actual
one-overlap experiment. Replacing the partner with an avoiding one
costs the conditional bit bound, after which the distinguished label
averages to the first row's score divided by its size. -/
theorem curvature_shared_label_product_bound {α : Type*} [DecidableEq α]
    (A : Finset α) (j k : ℕ) (hj : j+1 ≤ A.card) (hk : 0 < k)
    (hhalf : 2*k+j ≤ A.card) (hlarge : 2*j ≤ A.card)
    (c : α → ℝ) (f g : Finset α → ℝ)
    (hf : ∀ X ∈ A.powersetCard (j+1), |f X| ≤ 1)
    (hg : ∀ Y ∈ A.powersetCard k, |g Y| ≤ 1) :
    |𝔼 X ∈ A.powersetCard (j+1), 𝔼 y ∈ X,
      c y*f X*(𝔼 T ∈ ((A \ X).powersetCard (k-1)), g (insert y T))| ≤
      4*Real.sqrt ((∑ y ∈ A,(c y)^2)/(A.card : ℝ))/Real.sqrt k+
        Real.sqrt (𝔼 X ∈ A.powersetCard (j+1), ((∑ y ∈ X,c y)/(j+1 : ℕ))^2) := by
  classical
  let S := A.powersetCard (j+1)
  let H (X : Finset α) := 𝔼 T ∈ (A \ X).powersetCard k, g T
  let R (X : Finset α) (y : α) := 𝔼 T ∈ (A \ X).powersetCard (k-1), g (insert y T)
  let E := (4 : ℝ)*Real.sqrt ((∑ y ∈ A,(c y)^2)/(A.card : ℝ))/Real.sqrt k
  let V := 𝔼 X ∈ S, ((∑ y ∈ X,c y)/(j+1 : ℕ))^2
  have hS : S.Nonempty := powersetCard_nonempty.mpr hj
  have hkR (X : Finset α) (hX : X ∈ S) : k ≤ (A \ X).card := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hX).1,(mem_powersetCard.mp hX).2]
    omega
  have hm (X : Finset α) (hX : X ∈ S) : |H X| ≤ 1 := by
    have hne := powersetCard_nonempty.mpr (hkR X hX)
    change |𝔼 T ∈ (A \ X).powersetCard k, g T| ≤ 1
    apply abs_le.mpr
    exact ⟨by rw [← expect_const hne (-1 : ℝ)]
              exact expect_le_expect fun T hT => (abs_le.mp (hg T (powersetCard_mono sdiff_subset hT))).1,
      by rw [← expect_const hne (1 : ℝ)]
         exact expect_le_expect fun T hT => (abs_le.mp (hg T (powersetCard_mono sdiff_subset hT))).2⟩
  have hloc (X : Finset α) (hX : X ∈ A.powersetCard j) :
      |𝔼 y ∈ A \ X, c y*f (insert y X)*(R (insert y X) y-H (insert y X))| ≤ E := by
    let U := A \ X
    have hX' := mem_powersetCard.mp hX
    have hU : U.card = A.card-j := by rw [card_sdiff_of_subset hX'.1,hX'.2]
    have hroom : k+k ≤ U.card := by rw [hU]; omega
    have hv (y : α) (hy : y ∈ U) : R (insert y X) y-H (insert y X) = bitDifference U k g y := by
      have he : U.erase y = A \ insert y X := by
        ext x
        simp only [U,mem_sdiff,mem_insert,mem_erase]
        tauto
      have hr := curvature_present_label_mean U k hk (by omega : k ≤ U.card) y hy g
      have hh := curvature_absent_label_mean U k (by omega : k < U.card) y hy g
      rw [he] at hr hh
      rw [bitDifference]; dsimp only; rw [hr,hh]
      rfl
    have hh := curvature_shared_label_bit_bound U k hk hroom c (fun y => f (insert y X)) g
      (fun y hy => hf (insert y X) (mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp hy).1 hX'.1,
        by rw [card_insert_of_notMem (mem_sdiff.mp hy).2,hX'.2]⟩))
      (fun Y hY => hg Y (powersetCard_mono sdiff_subset hY))
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    have hUpos : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
    have hUbig : (A.card : ℝ) ≤ 2*U.card := by rw [hU]; exact_mod_cast (show A.card ≤ 2*(A.card-j) by omega)
    have hc (y : α) : 0 ≤ (c y)^2 := sq_nonneg _
    have hv₂ : (𝔼 y ∈ U, (c y)^2) ≤ 4*((∑ y ∈ A,(c y)^2)/A.card) := by
      rw [expect_eq_sum_div_card]
      refine (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ => hc y) hUpos.le).trans ?_
      have hsum : 0 ≤ ∑ y ∈ A, (c y)^2 := sum_nonneg fun y _ => hc y
      apply (div_le_iff₀ hUpos).mpr
      have hx := mul_le_mul_of_nonneg_left hUbig (div_nonneg hsum hApos.le)
      rw [div_mul_cancel₀ _ hApos.ne'] at hx
      nlinarith only [hx,mul_nonneg (div_nonneg hsum hApos.le) hUpos.le]
    rw [expect_congr rfl (fun y hy => by rw [hv y hy])]
    exact hh.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv₂) (by norm_num))
      (Real.sqrt_nonneg _)).trans_eq (by
        unfold E
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
        ring))
  have herr : |𝔼 X ∈ S, 𝔼 y ∈ X, c y*f X*(R X y-H X)| ≤ E := by
    have h := slice_distinguished_label_erasure A j
      (fun W y => c y*f (insert y W)*(R (insert y W) y-H (insert y W)))
    have h₀ : (𝔼 X ∈ S, 𝔼 y ∈ X, c y*f X*(R X y-H X)) =
        𝔼 X ∈ A.powersetCard (j+1), 𝔼 y ∈ X,
          c y*f (insert y (X.erase y))*(R (insert y (X.erase y)) y-H (insert y (X.erase y))) :=
      expect_congr rfl fun X _ => expect_congr rfl fun y hy => by rw [insert_erase hy]
    rw [h₀,h]
    have hne : (A.powersetCard j).Nonempty := powersetCard_nonempty.mpr (by omega)
    apply abs_le.mpr
    exact ⟨by rw [← expect_const hne (-E)]
              exact expect_le_expect fun X hX => (abs_le.mp (hloc X hX)).1,
      by rw [← expect_const hne E]
         exact expect_le_expect fun X hX => (abs_le.mp (hloc X hX)).2⟩
  let v (X : Finset α) := (∑ y ∈ X,c y)/(j+1 : ℕ)
  have hv (X : Finset α) (hX : X ∈ S) : (𝔼 y ∈ X, c y*f X*H X) = v X*(f X*H X) := by
    simp only [v,mul_assoc,expect_eq_sum_div_card,(mem_powersetCard.mp hX).2,← sum_mul]
    ring
  have hprod (X : Finset α) (hX : X ∈ S) : (f X*H X)^2 ≤ 1 := by
    have h := mul_le_mul (hf X hX) (hm X hX) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at h
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hprodmean : (𝔼 X ∈ S, (f X*H X)^2) ≤ 1 := by
    rw [← expect_const hS (1 : ℝ)]
    exact expect_le_expect hprod
  have hb : |𝔼 X ∈ S, 𝔼 y ∈ X, c y*f X*H X| ≤ Real.sqrt V := by
    rw [expect_congr rfl hv]
    have hh := expect_mul_sq_le_sq_mul_sq S v (fun X => f X*H X)
    apply (Real.le_sqrt (abs_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)).mpr
    rw [sq_abs]
    exact hh.trans ((mul_le_mul_of_nonneg_left hprodmean (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq (mul_one _))
  calc
    _ = |(𝔼 X ∈ S, 𝔼 y ∈ X, c y*f X*(R X y-H X))+(𝔼 X ∈ S, 𝔼 y ∈ X, c y*f X*H X)| := by
      rw [← expect_add_distrib]
      congr 1
      refine expect_congr rfl fun X _ => ?_
      rw [← expect_add_distrib]
      exact expect_congr rfl fun y _ => by ring
    _ ≤ E+Real.sqrt V := (abs_add_le ..).trans (add_le_add herr hb)

end WindowTree
