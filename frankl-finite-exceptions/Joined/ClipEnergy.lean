module

public import Mathlib.Order.Interval.Finset.Fin
public import Joined.ClipCoefficients

@[expose] public section

/-! Clipping a monotone vector changes its norm by a quantity controlled
by its end energy and the relative lengths of the ends. -/

open Finset

noncomputable section

namespace Diffuse

theorem clip_difference_energy {n : ℕ} (v : Vec n) (hv : Antitone v)
    (l u : Fin n) (hlu : l ≤ u) :
    ‖clipCoefficients v l u-v‖^2 ≤
      2*((∑ i ∈ Iio l, (v i)^2)+(∑ i ∈ Ioi u, (v i)^2)) +
      2*((l.val:ℝ)/((n:ℝ)-l.val)+((n:ℝ)-u.val)/((u.val:ℝ)+1))*‖v‖^2 := by
  let c := clipCoefficients v l u
  have hl₀ : 0 < (n:ℝ)-l.val := sub_pos.mpr (by exact_mod_cast l.isLt)
  have hu₀ : 0 < (u.val:ℝ)+1 := by positivity
  let lcap : ℝ := ‖v‖^2 / ((n:ℝ)-l.val)
  let ucap : ℝ := ‖v‖^2 / ((u.val:ℝ)+1)
  have hlc : 0 ≤ lcap := by positivity
  have huc : 0 ≤ ucap := by positivity
  have helper (p q : ℝ) : (p-q)^2 ≤ 2*p^2+2*q^2 := by nlinarith [sq_nonneg (p+q)]
  have hleft (i : Fin n) (hi : i < l) : (c i-v i)^2 ≤ 2*(v i)^2+2*lcap := by
    have he : c i = v l := by
      change v (max l (min u i)) = v l
      rw [min_eq_right (hi.le.trans hlu),max_eq_left hi.le]
    rw [he]
    by_cases h : 0 ≤ v l
    · have h' := hv hi.le
      nlinarith only [mul_nonneg h (sub_nonneg.mpr h'),sq_nonneg (v i),hlc]
    · have h' : (v l)^2 ≤ lcap :=
        (le_div_iff₀' hl₀).mpr (decreasing_coeff_lower_energy v hv l (le_of_not_ge h))
      linarith only [helper (v l) (v i),h']
  have hright (i : Fin n) (hi : u < i) : (c i-v i)^2 ≤ 2*(v i)^2+2*ucap := by
    have he : c i = v u := by
      change v (max l (min u i)) = v u
      rw [min_eq_left hi.le,max_eq_right hlu]
    rw [he]
    by_cases h : v u ≤ 0
    · have h' := hv hi.le
      nlinarith only [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr h'),sq_nonneg (v i),huc]
    · have h' : (v u)^2 ≤ ucap :=
        (le_div_iff₀' hu₀).mpr (decreasing_coeff_upper_energy v hv u (le_of_not_ge h))
      linarith only [helper (v u) (v i),h']
  have hp (i : Fin n) : (c i-v i)^2 ≤
      (if i < l then 2*(v i)^2+2*lcap else 0)+(if u < i then 2*(v i)^2+2*ucap else 0) := by
    by_cases h₁ : i < l
    · simp only [ite_eq_left h₁,ite_eq_right (not_lt_of_ge (h₁.le.trans hlu)),add_zero]
      exact hleft i h₁
    by_cases h₂ : u < i
    · simp only [ite_eq_right h₁,ite_eq_left h₂,zero_add]
      exact hright i h₂
    have he : c i = v i := by
      change v (max l (min u i)) = v i
      rw [min_eq_right (not_lt.mp h₂),max_eq_right (not_lt.mp h₁)]
    simp [h₁,h₂,he]
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (c i-v i)^2) ≤ _
  refine (sum_le_sum fun i _ => hp i).trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  have hset₁ : (univ : Finset (Fin n)).filter (fun i => i < l) = Iio l := by ext i; simp
  have hset₂ : (univ : Finset (Fin n)).filter (fun i => u < i) = Ioi u := by ext i; simp
  rw [hset₁,hset₂]
  have hsumL : (∑ i ∈ Iio l, (2*(v i)^2+2*lcap)) =
      2*(∑ i ∈ Iio l, (v i)^2)+2*(l.val:ℝ)*lcap := by
    rw [sum_add_distrib,← mul_sum,sum_const,Fin.card_Iio,nsmul_eq_mul]
    ring
  have hsumU : (∑ i ∈ Ioi u, (2*(v i)^2+2*ucap)) =
      2*(∑ i ∈ Ioi u, (v i)^2)+2*(n-1-u.val:ℕ)*ucap := by
    rw [sum_add_distrib,← mul_sum,sum_const,Fin.card_Ioi,nsmul_eq_mul]
    ring
  rw [hsumL,hsumU,show n-1-u.val = n-u.val-1 by omega,
    Nat.cast_sub (show 1 ≤ n-u.val by omega),Nat.cast_sub u.isLt.le]
  unfold lcap ucap
  have h : ((n:ℝ)-u.val-1) ≤ (n:ℝ)-u.val := by linarith
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(‖v‖^2/((u.val:ℝ)+1)) by positivity)
  calc
    _ ≤ 2*(∑ i ∈ Iio l,(v i)^2)+2*(l.val:ℝ)*(‖v‖^2/((n:ℝ)-l.val))+
      (2*(∑ i ∈ Ioi u,(v i)^2)+((n:ℝ)-u.val)*(2*(‖v‖^2/((u.val:ℝ)+1)))) := by
        nlinarith only [hh]
    _ = _ := by ring

end Diffuse
