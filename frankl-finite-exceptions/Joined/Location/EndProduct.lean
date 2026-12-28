module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Joined.Location.EndSlope

@[expose] public section

namespace Location

open Finset

private theorem cast_choose_ratio_as_product (n m i : ℕ) (hm : i ≤ m) :
    ((n.choose i : ℝ)/(m.choose i : ℝ)) =
      ∏ j ∈ range i, ((n-j : ℕ):ℝ)/((m-j : ℕ):ℝ) := by
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hi : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hm' : (0:ℝ) < m.choose i := by exact_mod_cast Nat.choose_pos hm
  field_simp

/-- Rewrite the left-end likelihood as the product of the per-deletion
corrections, retaining its specified rank law. -/
theorem left_end_product (L B d i k : ℕ)
    (hB : i+k ≤ B) (hL : i+d ≤ L) :
    leftEndLikelihood L B d i k =
      ∏ j ∈ range i, (1-(k:ℝ)/((B:ℝ)-j))/(1-(d:ℝ)/((L:ℝ)-j)) := by
  have hBC : (0:ℝ) < B.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ B)
  have hBI : (0:ℝ) < B.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ B)
  have hLC : (0:ℝ) < (L-i).choose d := by exact_mod_cast Nat.choose_pos (by omega : d ≤ L-i)
  have hLI : (0:ℝ) < (L-d).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ L-d)
  have h₁ := congrArg (fun n : ℕ => (n:ℝ)) (end_choose_zeros B k i)
  have h₂ := congrArg (fun n : ℕ => (n:ℝ)) (end_choose_zeros L d i)
  push_cast at h₁ h₂
  calc
    _ = (((B-k).choose i : ℝ)/(B.choose i : ℝ)) *
        ((L.choose i : ℝ)/((L-d).choose i : ℝ)) := by
      unfold leftEndLikelihood
      have h₃ : ((B-i).choose k : ℝ)/(B.choose k : ℝ) =
          ((B-k).choose i : ℝ)/(B.choose i : ℝ) := by
        rw [div_eq_div_iff hBC.ne' hBI.ne']
        linarith only [h₁]
      have h₄ : (L.choose d : ℝ)/((L-i).choose d : ℝ) =
          (L.choose i : ℝ)/((L-d).choose i : ℝ) := by
        rw [div_eq_div_iff hLC.ne' hLI.ne']
        linarith only [h₂]
      rw [h₃,h₄]
    _ = _ := by
      rw [cast_choose_ratio_as_product _ _ _ (by omega) ,cast_choose_ratio_as_product _ _ _ (by omega),
        ← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      push_cast [Nat.cast_sub (show k ≤ B by omega),Nat.cast_sub (show d ≤ L by omega),
        Nat.cast_sub (show j ≤ B-k by omega),Nat.cast_sub (show j ≤ L-d by omega),
        Nat.cast_sub (show j ≤ B by omega),Nat.cast_sub (show j ≤ L by omega)]
      have hBk : (j:ℝ)+k < B := by exact_mod_cast (show j+k < B by omega)
      have hLd : (j:ℝ)+d < L := by exact_mod_cast (show j+d < L by omega)
      have hBL : (0:ℝ) < (B:ℝ)-j := by linarith only [hBk, Nat.cast_nonneg (α:=ℝ) k]
      have hLL : (0:ℝ) < (L:ℝ)-j := by linarith only [hLd, Nat.cast_nonneg (α:=ℝ) d]
      have hLL' : 1-(d:ℝ)/((L:ℝ)-j) ≠ 0 :=
        (sub_pos.mpr ((div_lt_one hLL).mpr (by linarith))).ne'
      field_simp
      ring

/-- Product lower bound from the sum of nonnegative factor errors. -/
theorem product_lower_of_factor_errors {ι : Type*} (S : Finset ι) (R E : ι → ℝ)
    (hR : ∀ i ∈ S, 0 ≤ R i)
    (hE : ∀ i ∈ S, 0 ≤ E i ∧ 1-E i ≤ R i) :
    1-∑ i ∈ S, E i ≤ ∏ i ∈ S, R i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have h₁ := ih (fun i hi => hR i (mem_insert_of_mem hi))
      (fun i hi => hE i (mem_insert_of_mem hi))
    have h₂ := hE x (mem_insert_self _ _)
    have hp : 0 ≤ ∏ i ∈ S, R i := prod_nonneg fun i hi => hR i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ S, E i := sum_nonneg fun i hi => (hE i (mem_insert_of_mem hi)).1
    rw [sum_insert hx,prod_insert hx]
    by_cases hs : 0 ≤ 1-∑ i ∈ S, E i
    · have hxy := mul_le_mul h₂.2 h₁ hs (hR x (mem_insert_self _ _))
      nlinarith only [hxy,mul_nonneg h₂.1 hsum]
    · have h := mul_nonneg (hR x (mem_insert_self _ _)) hp
      linarith only [h,h₂.1,lt_of_not_ge hs]


theorem right_end_product (L B d i k : ℕ)
    (hB : k ≤ B) (hL : d ≤ L) :
    rightEndLikelihood L B d i k =
      ∏ j ∈ range i, (1-(d:ℝ)/((L:ℝ)+i-j))/(1-(k:ℝ)/((B:ℝ)+i-j)) := by
  have hBC : (0:ℝ) < B.choose k := by exact_mod_cast Nat.choose_pos hB
  have hBIC : (0:ℝ) < (B+i-k).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ B+i-k)
  have hLC : (0:ℝ) < (L+i).choose d := by exact_mod_cast Nat.choose_pos (by omega : d ≤ L+i)
  have hLI : (0:ℝ) < (L+i).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ L+i)
  have h₁ := congrArg (fun n : ℕ => (n:ℝ)) (end_choose_zeros (B+i) k i)
  have h₂ := congrArg (fun n : ℕ => (n:ℝ)) (end_choose_zeros (L+i) d i)
  rw [Nat.add_sub_cancel] at h₁ h₂
  push_cast at h₁ h₂
  calc
    _ = (((B+i).choose i : ℝ)/((B+i-k).choose i : ℝ)) *
        (((L+i-d).choose i : ℝ)/((L+i).choose i : ℝ)) := by
      unfold rightEndLikelihood
      have h₃ : ((B+i).choose k : ℝ)/(B.choose k : ℝ) =
          ((B+i).choose i : ℝ)/((B+i-k).choose i : ℝ) := by
        rw [div_eq_div_iff hBC.ne' hBIC.ne']
        linarith only [h₁]
      have h₄ : (L.choose d : ℝ)/((L+i).choose d : ℝ) =
          ((L+i-d).choose i : ℝ)/((L+i).choose i : ℝ) := by
        rw [div_eq_div_iff hLC.ne' hLI.ne']
        linarith only [h₂]
      rw [h₃,h₄]
    _ = _ := by
      rw [cast_choose_ratio_as_product _ _ _ (by omega) ,cast_choose_ratio_as_product _ _ _ (by omega),
        ← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      push_cast [Nat.cast_sub (show k ≤ B+i by omega),Nat.cast_sub (show d ≤ L+i by omega),
        Nat.cast_sub (show j ≤ B+i-k by omega),Nat.cast_sub (show j ≤ L+i-d by omega),
        Nat.cast_sub (show j ≤ B+i by omega),Nat.cast_sub (show j ≤ L+i by omega)]
      have hBk : (j:ℝ)+k < (B:ℝ)+i := by exact_mod_cast (show j+k < B+i by omega)
      have hLd : (j:ℝ)+d < (L:ℝ)+i := by exact_mod_cast (show j+d < L+i by omega)
      have hBL : (0:ℝ) < (B:ℝ)+i-j := by linarith only [hBk, Nat.cast_nonneg (α:=ℝ) k]
      have hLL : (0:ℝ) < (L:ℝ)+i-j := by linarith only [hLd, Nat.cast_nonneg (α:=ℝ) d]
      have hBL' : 1-(k:ℝ)/((B:ℝ)+i-j) ≠ 0 :=
        (sub_pos.mpr ((div_lt_one hBL).mpr (by linarith))).ne'
      field_simp
      ring

/-- At a fixed rank, perturbing the two lengths by the same number of
zeros changes the two cell frequencies by at most this explicit bound.
The sign of the length change may be either positive or negative. -/
theorem end_factor_frequency_error (B L k p i j : ℝ) (hB : 0 < B) (hBL : B ≤ L)
    (hp : 0 ≤ p) (hi : 0 ≤ i) (hiB : i ≤ B/2) (hj : |j| ≤ i) :
    |k/(B+j)-p*L/(L+j)| ≤ 2*|k-p*B|/B+4*p*i/B := by
  have hj₀ := (abs_le.mp hj).1
  have hj₁ := (abs_le.mp hj).2
  have hL : 0 < L := hB.trans_le hBL
  have hBd : 0 < B+j := by linarith only [hB,hiB,hj₀]
  have hLd : 0 < L+j := by linarith only [hB,hBL,hiB,hj₀]
  have hEq : k/(B+j)-p*L/(L+j) =
      (k-p*B)/(B+j) + (p*j*(B-L))/((B+j)*(L+j)) := by
    field_simp
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hBd,div_le_div_iff₀ hBd hB]
    nlinarith only [mul_nonneg (abs_nonneg (k-p*B)) (show 0 ≤ B+2*j by linarith only [hiB,hj₀])]
  · rw [abs_div,abs_of_pos (mul_pos hBd hLd),abs_mul,abs_mul,abs_of_nonneg hp,
      abs_of_nonpos (sub_nonpos.mpr hBL),div_le_div_iff₀ (mul_pos hBd hLd) hB]
    have hProd : B*L ≤ 4*((B+j)*(L+j)) := by
      have h₁ : B ≤ 2*(B+j) := by linarith only [hiB,hj₀]
      have h₂ : L ≤ 2*(L+j) := by linarith only [hBL,hiB,hj₀]
      nlinarith only [mul_le_mul h₁ h₂ hL.le (by positivity)]
    calc
      _ ≤ p*i*L*B := by
        have h := mul_le_mul hj (show L-B ≤ L by linarith)
          (by linarith : 0 ≤ L-B) hi
        nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hp hB.le)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hProd (mul_nonneg hp hi)]

/-- When both frequencies are at most one half, a ratio of the two
zero fractions deviates by at most twice the frequency difference. -/
theorem end_factor_ratio_error (p q e : ℝ) (hp : p ≤ 1/2) (hq : q ≤ 1/2)
    (h : |p-q| ≤ e) :
    |(1-p)/(1-q)-1| ≤ 2*e ∧ |(1-q)/(1-p)-1| ≤ 2*e := by
  have hp₀ : 0 < 1-p := by linarith
  have hq₀ : 0 < 1-q := by linarith
  have h₁ : (1-p)/(1-q)-1 = (q-p)/(1-q) := by field_simp; ring
  have h₂ : (1-q)/(1-p)-1 = (p-q)/(1-p) := by field_simp; ring
  rw [h₁,h₂,abs_div,abs_div,abs_of_pos hp₀,abs_of_pos hq₀,abs_sub_comm q p,
    div_le_iff₀ hp₀,div_le_iff₀ hq₀]
  have he := (abs_nonneg (p-q)).trans h
  exact ⟨by nlinarith only [h,mul_nonneg he (show 0 ≤ 1-2*q by linarith)],
    by nlinarith only [h,mul_nonneg he (show 0 ≤ 1-2*p by linarith)]⟩

end Location
