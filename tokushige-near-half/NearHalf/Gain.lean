module

public import NearHalf.Moment

@[expose] public section

/-! Quantitative deletion gain. The relative mass changes need not agree. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {r n : ℕ} {p P : ℝ}

private theorem expand_prod {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i)
    {q : ℝ} (hq : 0 ≤ q) (s : Finset (Fin r)) :
    1 + q * ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 + q*d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have e := mul_nonneg (mul_nonneg hq (hd i))
      (mul_nonneg hq (sum_nonneg (s := s) (fun j _ => hd j)))
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by have := hd i; positivity))
    linarith only [e]

private theorem gain (hr : 3 ≤ r) (_hp : 9/20 ≤ p) (hu : p ≤ 11/20)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) (sm : ∀ i, d i ≤ 1/10)
    {j : Fin r} (hj : ∀ i, d j ≤ d i) (k : Fin r) :
    1 + 7/50*d k ≤ ∏ i, (if i = j then 1-p*d i else 1+(1-p)*d i) := by
  let s := univ.erase j
  let S := ∑ i ∈ s, d i
  have hs : 2*d j ≤ S := by
    have h := sum_le_sum (s := s) (fun i _ => hj i)
    rw [sum_const,nsmul_eq_mul] at h
    have hc : 2 ≤ s.card := by simp [s,card_erase_of_mem]; omega
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hd j)) h
  have hk : d k ≤ S := by
    by_cases e : k = j
    · rw [e]; linarith [hd j]
    exact single_le_sum (f := d) (fun i _ => hd i) (mem_erase.mpr ⟨e,mem_univ k⟩)
  have ha : p*d j ≤ 11/20*d j := mul_le_mul_of_nonneg_right hu (hd j)
  have hb : 189/200 ≤ 1-p*d j := by linarith [sm j]
  have hc : 189/200*(9/20) ≤ (1-p*d j)*(1-p) :=
    mul_le_mul hb (by linarith) (by norm_num) (by linarith)
  rw [← mul_prod_erase _ _ (mem_univ j),if_pos rfl]
  have eq : (∏ i ∈ s, if i = j then 1-p*d i else 1+(1-p)*d i) =
      ∏ i ∈ s, (1+(1-p)*d i) :=
    prod_congr rfl fun _ hi => if_neg (mem_erase.mp hi).1
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (expand_prod hd
    (show 0 ≤ 1-p by linarith) s) (by linarith))
  have hS : 0 ≤ S := (hd k).trans hk
  change _ ≤ (1-p*d j)*(1+(1-p)*S)
  linarith only [hk,ha,hs,hS,mul_le_mul_of_nonneg_right hc hS]

/-- One row goes low. The product increase pays for every absolute section gap. -/
theorem improve (hr : 3 ≤ r) (hp : 9/20 ≤ p) (hu : p ≤ 11/20)
    (hP : 0 < P) {F : Fin r → Family (n+1)} (up : ∀ i, Up (F i))
    (big : P ≤ productMass p F) {x : Fin (n+1)} (sm : Small p x F) :
    ∃ j, productMass p F ≤ productMass p (chooseRows x F j) ∧
      ∀ i, 7/50*P * diffMass p x (F i) ≤
        productMass p (chooseRows x F j) - productMass p F := by
  have pos : 0 < p := by linarith
  let M := fun i => μ p (F i)
  let d := fun i => diffMass p x (F i) / M i
  have hm (i) : 0 < M i := hP.trans_le (big.trans (row_le pos hu F i))
  have hd (i) : 0 ≤ d i := div_nonneg
    (sub_nonneg.mpr (mono_mass pos hu (nested x (up i)))) (hm i).le
  have small (i) : d i ≤ 1/10 := (div_le_iff₀ (hm i)).mpr (by
    change diffMass p x (F i) ≤ 1/10 * μ p (F i)
    linarith [sm i])
  have eq (i) : d i * M i = diffMass p x (F i) := div_mul_cancel₀ _ (hm i).ne'
  obtain ⟨j,_,hj⟩ := exists_min_image univ d ⟨⟨0,by omega⟩,mem_univ _⟩
  let R := fun i => if i = j then 1-p*d i else 1+(1-p)*d i
  have fac (i) : μ p (chooseRows x F j i) = M i * R i := by
    have e : M i = (1-p)*μ p (lo x (F i)) + p*μ p (hi x (F i)) := mix p x _
    have h := eq i
    unfold diffMass at h
    unfold chooseRows R
    split <;> linarith only [e,h,congrArg (fun z => p*z) h]
  have prod : productMass p (chooseRows x F j) = productMass p F * ∏ i, R i := by
    simp only [productMass,fac,prod_mul_distrib,M]
  have bound (i) : 7/50*P * diffMass p x (F i) ≤
      productMass p (chooseRows x F j) - productMass p F := by
    have h := mul_le_mul_of_nonneg_left
      (gain hr hp hu hd small (fun i => hj i (mem_univ _)) i) (hP.le.trans big)
    have hle : diffMass p x (F i) ≤ d i := by
      rw [← eq i]
      exact mul_le_of_le_one_right (hd i) (mass_le pos hu _)
    rw [prod]
    have a := mul_le_mul hle big hP.le (hd i)
    unfold R
    linarith only [h,a]
  have nn : 0 ≤ diffMass p x (F j) := sub_nonneg.mpr (mono_mass pos hu (nested x (up j)))
  exact ⟨j,sub_nonneg.mp (le_trans (by positivity) (bound j)),bound⟩
end NearHalf
