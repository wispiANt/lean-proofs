module

public import Joined.Recover.HitLog
public import Joined.Recover.WidthGeometry

@[expose] public section

open Finset

namespace Window.Recover

theorem avoidance_ratio_falling {n d m : ℕ} (h : d+m ≤ n) :
    ((n-m).choose d : ℝ)/(n.choose d) =
      ((n-d).descFactorial m : ℝ)/(n.descFactorial m) := by
  have hdm : d ≤ n-m := by omega
  have hmd : m ≤ n-d := by omega
  have hm : m ≤ n := by omega
  have hd : d ≤ n := by omega
  have h₁ : (n.choose d : ℝ)*d.factorial*(n-d).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd
  have h₂ : ((n-m).choose d : ℝ)*d.factorial*(n-d-m).factorial=(n-m).factorial := by
    rw [show n-d-m=n-m-d by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdm
  have h₃ : ((n-m).factorial : ℝ)*n.descFactorial m=n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  have h₄ : ((n-d-m).factorial : ℝ)*(n-d).descFactorial m=(n-d).factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hmd
  have hd' : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have hm' : (n.descFactorial m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hm).ne'
  field_simp [hd',hm']
  apply mul_right_cancel₀ (show (d.factorial : ℝ)*(n-d-m).factorial ≠ 0 by positivity)
  calc
    _ = (((n-m).choose d : ℝ)*d.factorial*(n-d-m).factorial)*n.descFactorial m := by ring
    _ = n.factorial := by rw [h₂,h₃]
    _ = _ := by rw [← h₁,← h₄]; ring

/-- Exact product for the no-hit probability. -/
theorem avoidance_ratio_product {n d m : ℕ} (h : d+m ≤ n) :
    ((n-m).choose d : ℝ)/(n.choose d) =
      ∏ i ∈ range m, (1-(d : ℝ)/((n : ℝ)-i)) := by
  rw [avoidance_ratio_falling h,Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
    Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hdi : i ≤ n-d := by omega
  have hin : i < n := by omega
  have hd : d ≤ n := by omega
  rw [Nat.cast_sub hdi,Nat.cast_sub hd,Nat.cast_sub hin.le]
  have hden : (i : ℝ) < n := by exact_mod_cast hin
  field_simp [(sub_pos.mpr hden).ne'] <;> ring

/-- Uniform bounds for the logarithm of the no-hit probability as the
sample and the tested segment both have small relative size. -/
theorem avoidance_ratio_log_bounds {n d m : ℕ} (hn : 0 < n)
    (hd : 4*d ≤ n) (hm : 4*m ≤ n) :
    -((m : ℝ)*d/n)-8*((m : ℝ)*d/n)*((m : ℝ)/n+(d : ℝ)/n) ≤
      Real.log (((n-m).choose d : ℝ)/(n.choose d)) ∧
    Real.log (((n-m).choose d : ℝ)/(n.choose d)) ≤ -((m : ℝ)*d/n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (4 : ℝ)*d ≤ n := by exact_mod_cast hd
  have hm' : (4 : ℝ)*m ≤ n := by exact_mod_cast hm
  have hFit : d+m ≤ n := by omega
  let v (i : ℕ) := (d : ℝ)/((n : ℝ)-i)
  let p := (d : ℝ)/n
  let q := (m : ℝ)/n
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hv (i : ℕ) (hi : i ∈ range m) :
      0 ≤ v i ∧ p ≤ v i ∧ v i ≤ 1/2 ∧ v i ≤ 2*p ∧ v i-p ≤ 2*p*q := by
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
    have hden : 0 < (n : ℝ)-i := by linarith only [hi',hm',hn']
    have hden' : (n : ℝ)/2 ≤ (n : ℝ)-i := by linarith only [hi',hm',hn']
    have hid : v i ≤ 2*p := by
      refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden').trans_eq ?_
      dsimp [p]
      ring
    refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le,?_,?_,hid,?_⟩
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden (by linarith)
    · apply (div_le_iff₀ hden).mpr
      linarith only [hd',hm',hi',hn']
    · have he : v i-p = p*((i : ℝ)/((n : ℝ)-i)) := by
        dsimp [v,p]
        field_simp [hn'.ne',hden.ne'] <;> ring
      rw [he]
      have he' : (i : ℝ)/((n : ℝ)-i) ≤ 2*q := by
        have h₁ := div_le_div_of_nonneg_right hi' hden.le
        have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m)
          (show 0 < (n : ℝ)/2 by positivity) hden'
        exact (h₁.trans h₂).trans_eq (by dsimp [q]; ring)
      nlinarith only [mul_le_mul_of_nonneg_left he' hp]
  rw [avoidance_ratio_product hFit]
  have hPos (i : ℕ) (hi : i ∈ range m) : 0 < 1-v i := by linarith only [(hv i hi).2.2.1]
  change -((m : ℝ)*d/n)-_ ≤ Real.log (∏ i ∈ range m, (1-v i)) ∧ _
  rw [Real.log_prod (fun i hi => (hPos i hi).ne')]
  have hlo (i : ℕ) (hi : i ∈ range m) : -p-8*p*(q+p) ≤ Real.log (1-v i) := by
    obtain ⟨hvi,_,hHalf,hTwo,hErr⟩ := hv i hi
    have hvp := hPos i hi
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hvp)
    rw [Real.log_inv] at hl
    have he : (1-v i)⁻¹-1=v i+(v i)^2/(1-v i) := by
      field_simp [hvp.ne'] <;> ring
    rw [he] at hl
    have hsq : (v i)^2/(1-v i) ≤ 2*(v i)^2 := by
      apply (div_le_iff₀ hvp).mpr
      have h := mul_le_mul_of_nonneg_left hHalf (sq_nonneg (v i))
      nlinarith only [h]
    have hs := mul_le_mul hTwo hTwo hvi (by positivity : 0 ≤ 2*p)
    nlinarith only [hl,hsq,hs,hErr,show 0 ≤ p*q by positivity]
  have hhi (i : ℕ) (hi : i ∈ range m) : Real.log (1-v i) ≤ -p := by
    have he := Real.log_le_sub_one_of_pos (hPos i hi)
    linarith only [he,(hv i hi).2.1]
  constructor
  · have hs := sum_le_sum (s := range m) hlo
    simp only [sum_const,card_range,nsmul_eq_mul] at hs
    exact (show -((m : ℝ)*d/n)-8*((m : ℝ)*d/n)*(q+p) =
      (m : ℝ)*(-p-8*p*(q+p)) by dsimp [p]; ring).le.trans hs
  · have hs := sum_le_sum (s := range m) hhi
    simp only [sum_const,card_range,nsmul_eq_mul] at hs
    exact hs.trans_eq (by dsimp [p]; ring)

end Window.Recover
