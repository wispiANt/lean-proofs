module

public import Joined.Location.PrecisionBandMoments

@[expose] public section

namespace Location

open Finset

private theorem quadratic_rank_envelope (A : ℝ) (hA : 0 < A) (N : ℕ) :
    ∑ j ∈ range N, (j+1:ℝ)/(1+(j+1:ℝ)^2/A)^2 ≤ A := by
  let F (j : ℕ) := A^2/(A+(j:ℝ)^2)
  have hterm (j : ℕ) : (j+1:ℝ)/(1+(j+1:ℝ)^2/A)^2 ≤ F j-F (j+1) := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    have h₁ : 0 < A+(j:ℝ)^2 := by positivity
    have h₂ : 0 < A+((j:ℝ)+1)^2 := by positivity
    dsimp [F]
    push_cast
    have hden : (1+((j:ℝ)+1)^2/A)^2 = (A+((j:ℝ)+1)^2)^2/A^2 := by
      field_simp
    rw [hden,div_div_eq_mul_div]
    have he : A^2/(A+(j:ℝ)^2)-A^2/(A+((j:ℝ)+1)^2) =
        A^2*(2*(j:ℝ)+1)/((A+(j:ℝ)^2)*(A+((j:ℝ)+1)^2)) := by
      field_simp
      ring
    rw [he, pow_two (A+((j:ℝ)+1)^2),mul_comm ((j:ℝ)+1)]
    have hprod : (A+(j:ℝ)^2)*(A+((j:ℝ)+1)^2) ≤ (A+((j:ℝ)+1)^2)*(A+((j:ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hj]) h₂.le
    calc
      _ ≤ (A^2*((j:ℝ)+1))/((A+(j:ℝ)^2)*(A+((j:ℝ)+1)^2)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h₁ h₂) hprod
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hj]) (sq_nonneg A)) (by positivity)

  have hsum : ∑ j ∈ range N, (F j-F (j+1)) = F 0-F N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih]
      ring
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [hsum]
  have hzero : F 0 = A := by dsimp [F]; norm_num; field_simp
  rw [hzero]
  exact sub_le_self _ (by dsimp [F]; positivity)

private theorem exp_neg_le_inverse_square {x y : ℝ} (hx : 0 < x)
    (h : x ≤ Real.exp (y/2)) : Real.exp (-y) ≤ 1/x^2 := by
  rw [Real.exp_neg, ← one_div (Real.exp y)]
  apply one_div_le_one_div_of_le (by positivity)
  have hh := pow_le_pow_left₀ hx.le h 2
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh

/-- A rank weighted by its displacement has total Gaussian part of order
the variance and a uniformly bounded exponential part. -/
theorem rank_bernstein_first_moment (c v : ℝ) (hc : 0 < c) (hv : 0 < v) (N : ℕ) :
    ∑ j ∈ range N, (j+1:ℝ)*Real.exp (-c*min ((j+1:ℝ)^2/v) (j+1)) ≤
      2*v/c+8/c^2 := by
  let A := 2*v/c
  let B := 8/c^2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hpoint (j : ℕ) :
      (j+1:ℝ)*Real.exp (-c*min ((j+1:ℝ)^2/v) (j+1)) ≤
        (j+1:ℝ)/(1+(j+1:ℝ)^2/A)^2+(j+1:ℝ)/(1+(j+1:ℝ)^2/B)^2 := by
    let t : ℝ := j+1
    have ht : 0 ≤ t := by unfold t; positivity
    have hcvt : 1+t^2/A ≤ Real.exp (c*(t^2/v)/2) := by
      have he : t^2/A = c*(t^2/v)/2 := by unfold A; field_simp
      rw [he]
      simpa only [add_comm] using Real.add_one_le_exp (c*(t^2/v)/2)
    have hct : 1+t^2/B ≤ Real.exp (c*t/2) := by
      have he : t^2/B = (c*t/2)^2/2 := by unfold B; field_simp; ring
      rw [he]
      have hct₀ : 0 ≤ c*t/2 := by positivity
      have hz := Real.quadratic_le_exp_of_nonneg hct₀
      linarith only [hct₀,hz]
    have hg := exp_neg_le_inverse_square (by positivity : 0 < 1+t^2/A) hcvt
    have he := exp_neg_le_inverse_square (by positivity : 0 < 1+t^2/B) hct
    change t*Real.exp (-c*min (t^2/v) t) ≤ _
    by_cases hmin : t^2/v ≤ t
    · rw [min_eq_left hmin, neg_mul]
      rw [← mul_one_div t]
      exact (mul_le_mul_of_nonneg_left hg ht).trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right (le_of_not_ge hmin), neg_mul]
      rw [← mul_one_div t ((1+t^2/B)^2)]
      exact (mul_le_mul_of_nonneg_left he ht).trans (le_add_of_nonneg_left (by positivity))
  refine (sum_le_sum fun j _ => hpoint j).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (quadratic_rank_envelope A hA N) (quadratic_rank_envelope B hB N)

end Location

namespace Location

open Finset

/-- Signed-rank version of the first-moment estimate, retaining the factor
from the atom bound. -/
theorem rank_discrepancy_moment (S : Finset ℤ) (N : ℕ) (w e : ℤ → ℝ)
    (c v A B : ℝ) (hc : 0 < c) (hv : 0 < v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hN : ∀ j ∈ S, j.natAbs ≤ N)
    (hw : ∀ j ∈ S, 0 ≤ w j ∧ w j ≤ A)
    (he : ∀ j ∈ S, e j ≤ B*Real.exp (-c*min ((j.natAbs:ℝ)^2/v) j.natAbs)) :
    ∑ j ∈ S, w j*(j.natAbs:ℝ)*e j ≤ 2*A*B*(2*v/c+8/c^2) := by
  let F (k : ℕ) := (k+1:ℝ)*Real.exp (-c*min ((k+1:ℝ)^2/v) (k+1))
  let Q (j : ℤ) := w j*(j.natAbs:ℝ)*e j
  let J (j : ℤ) := j.natAbs-1
  have hQ (T : Finset ℤ) (hT : T ⊆ S) (hinj : Set.InjOn J (↑T : Set ℤ))
      (hnz : ∀ j ∈ T, j ≠ 0) : ∑ j ∈ T,Q j ≤ A*B*(∑ k ∈ range N,F k) := by
    rw [mul_sum]
    apply sum_le_sum_of_injOn J hinj
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      have hpos := Int.natAbs_pos.mpr (hnz j hj)
      have hcap := hN j (hT hj)
      exact mem_range.mpr (by unfold J; omega)
    · intro j hj
      have hpos := Int.natAbs_pos.mpr (hnz j hj)
      have hshift : ((J j:ℕ):ℝ)+1 = j.natAbs := by
        exact_mod_cast (show J j+1 = j.natAbs by unfold J; omega)
      have h := hT hj
      have hexp : 0 ≤ B*Real.exp (-c*min ((j.natAbs:ℝ)^2/v) j.natAbs) := by positivity
      unfold Q F
      rw [hshift]
      calc
        _ ≤ w j*(j.natAbs:ℝ)*(B*Real.exp (-c*min ((j.natAbs:ℝ)^2/v) j.natAbs)) :=
          mul_le_mul_of_nonneg_left (he j h) (by have := (hw j h).1; positivity)
        _ ≤ A*(j.natAbs:ℝ)*(B*Real.exp (-c*min ((j.natAbs:ℝ)^2/v) j.natAbs)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw j h).2 (by positivity)) hexp
        _ = _ := by ring
    · intro _ _ _
      dsimp [F]
      positivity
  have hPos : ∑ j ∈ S.filter (fun j : ℤ => 0 < j), Q j ≤ A*B*(∑ k ∈ range N,F k) := by
    apply hQ _ (filter_subset _ _) _ (fun j hj => ne_of_gt (mem_filter.mp hj).2)
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (show x ∈ S.filter _ from hx)).2
    have hy' := (mem_filter.mp (show y ∈ S.filter _ from hy)).2
    have hxn := Int.natAbs_of_nonneg hx'.le
    have hyn := Int.natAbs_of_nonneg hy'.le
    unfold J at hxy
    omega
  have hNeg : ∑ j ∈ S.filter (fun j : ℤ => j < 0), Q j ≤ A*B*(∑ k ∈ range N,F k) := by
    apply hQ _ (filter_subset _ _) _ (fun j hj => ne_of_lt (mem_filter.mp hj).2)
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (show x ∈ S.filter _ from hx)).2
    have hy' := (mem_filter.mp (show y ∈ S.filter _ from hy)).2
    have hxn := Int.natAbs_of_nonneg (neg_nonneg.mpr hx'.le)
    have hyn := Int.natAbs_of_nonneg (neg_nonneg.mpr hy'.le)
    rw [Int.natAbs_neg] at hxn hyn
    unfold J at hxy
    omega
  have hsplit : ∑ j ∈ S,Q j = (∑ j ∈ S.filter (fun j : ℤ => 0 < j), Q j)+
      ∑ j ∈ S.filter (fun j : ℤ => j < 0), Q j := by
    rw [← sum_filter_add_sum_filter_not S (fun j : ℤ => 0 < j) Q]
    congr 1
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy j 0 with hj|rfl|hj
    · simp [hj,not_lt_of_ge hj.le]
    · simp [Q]
    · simp [hj,not_lt_of_ge hj.le]
  change ∑ j ∈ S,Q j ≤ _
  rw [hsplit]
  have hF : (∑ k ∈ range N,F k) ≤ 2*v/c+8/c^2 := rank_bernstein_first_moment c v hc hv N
  calc
    _ ≤ A*B*(∑ k ∈ range N,F k)+A*B*(∑ k ∈ range N,F k) := add_le_add hPos hNeg
    _ = 2*A*B*(∑ k ∈ range N,F k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)

end Location
