module
public import CrossMany.Practical
@[expose] public section
noncomputable section
open Finset
namespace CrossMany
variable {r : ℕ}

private theorem fraction_loss (A v : Fin r → ℝ) (ha : ∀ i, A i < 1) (hv : ∀ i, v i < 1)
    (J : Finset (Fin r)) :
    1 - (∑ i ∈ J, max (A i - v i) 0 / (1-A i)) ≤
      ∏ i ∈ J, (1-A i)/(1-v i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [sum_insert hi,prod_insert hi]
    let P := ∏ j ∈ J, (1-A j)/(1-v j)
    let d := max (A i-v i) 0 / (1-A i)
    have d0 : 0 ≤ d := div_nonneg (le_max_right _ _) (sub_pos.mpr (ha i)).le
    have p0 : 0 ≤ P := prod_nonneg fun j _ =>
      (div_pos (sub_pos.mpr (ha j)) (sub_pos.mpr (hv j))).le
    have s0 : 0 ≤ ∑ j ∈ J, max (A j-v j) 0 / (1-A j) := sum_nonneg fun j _ =>
      div_nonneg (le_max_right _ _) (sub_pos.mpr (ha j)).le
    have e : 1-d ≤ (1-A i)/(1-v i) := by
      rcases le_total (A i) (v i) with h|h
      · exact (sub_le_self _ d0).trans ((one_le_div (sub_pos.mpr (hv i))).mpr (by linarith))
      unfold d
      rw [max_eq_left (sub_nonneg.mpr h)]
      have a := sub_pos.mpr (ha i)
      have b := sub_pos.mpr (hv i)
      field_simp
      nlinarith [sq_nonneg (A i-v i)]
    change 1-(d+_) ≤ _ * P
    by_cases h : 1 ≤ d
    · exact le_trans (by linarith : 1-(d+_) ≤ 0)
        (mul_nonneg (div_pos (sub_pos.mpr (ha i)) (sub_pos.mpr (hv i))).le p0)
    apply le_trans _ (mul_le_mul_of_nonneg_right e p0)
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1-d))
    linarith [mul_nonneg d0 s0]

def singleMass (A : Fin r → ℝ) (i : Fin r) :=
  A i * ∏ j ∈ univ.erase i, (1-A j)

/-- Coordinatewise bounds on singleton probabilities control the sum of all
positive marginal discrepancies on the branch with total mass below one. -/
theorem contraction (A v : Fin r → ℝ) (ha : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i < 1)
    (hv : ∀ i, v i < 1) (hb : ∑ i, A i ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i, singleMass A i ≤ (v i+e) * ∏ j ∈ univ.erase i, (1-v j)) :
    (1-∑ i, A i) * (∑ i, max (A i-v i) 0) ≤ r*e := by
  let d := fun i => max (A i-v i) 0
  let f := fun i => d i/(1-A i)
  let B := ∑ i, A i
  have f0 (i) : 0 ≤ f i := div_nonneg (le_max_right _ _) (sub_pos.mpr (h1 i)).le
  have row (i) : d i ≤ e+A i*((∑ j, f j)-f i) := by
    rw [← sum_erase_eq_sub (mem_univ i)]
    have a := mul_le_mul_of_nonneg_left (fraction_loss A v h1 hv (univ.erase i)) (ha i)
    rw [prod_div_distrib,← mul_div_assoc] at a
    have b := a.trans ((div_le_iff₀
      (prod_pos (s := univ.erase i) (f := fun j => 1-v j)
        (fun j _ => sub_pos.mpr (hv j)))).mpr (h i))
    apply max_le
    · change A i*(1-∑ j ∈ univ.erase i, f j) ≤ v i+e at b
      linarith
    exact add_nonneg he (mul_nonneg (ha i) (sum_nonneg fun j _ => f0 j))
  have col (j) : (B-A j)*f j ≤ B*d j := by
    have l : B-A j ≤ B*(1-A j) := by nlinarith [ha j,show B ≤ 1 from hb]
    have u := mul_le_mul_of_nonneg_right l (f0 j)
    rwa [mul_assoc,show (1-A j)*f j = d j from mul_div_cancel₀ _ (sub_pos.mpr (h1 j)).ne'] at u
  have a := sum_le_sum (s := univ) (fun i _ => row i)
  have b := sum_le_sum (s := univ) (fun i _ => col i)
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sum_mul] at a
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at b
  change (1-B)*(∑ i, d i) ≤ r*e
  unfold B at *
  linarith
end CrossMany
