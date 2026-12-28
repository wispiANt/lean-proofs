module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset Set MeasureTheory
open scoped Interval BigOperators

namespace WindowRanks

/-- The integer one-sided survival sum near a rounded center. This
bound remains linear when the centered moment scale is below one. -/
theorem discrete_clipped_power_sum (N : ℕ) (s p : ℝ) (hs : 0 ≤ s) (hp : 1 < p) :
    (∑ i ∈ range N, min 1 ((s/((i : ℝ)+1))^p)) ≤ (1+1/(p-1))*s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [Real.zero_rpow (show p ≠ 0 by linarith only [hp])]
  let g (x : ℝ) := (s/max s x)^p
  have hMaxPos (x : ℝ) : 0 < max s x := hs.trans_le (le_max_left _ _)
  have hCont : Continuous g :=
    (continuous_const.div (continuous_const.max continuous_id) (fun x => (hMaxPos x).ne')).rpow_const
      (fun x => Or.inl (div_pos hs (hMaxPos x)).ne')
  have hAnti : Antitone g := by
    intro x y hxy
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hs.le (hMaxPos x) (max_le_max_left _ hxy)) (by linarith only [hp])
  have hG (i : ℕ) : min 1 ((s/((i : ℝ)+1))^p) = g ((i : ℝ)+1) := by
    dsimp [g]
    by_cases h : (i : ℝ)+1 ≤ s
    · rw [max_eq_left h,div_self hs.ne',Real.one_rpow,min_eq_left]
      exact Real.one_le_rpow ((one_le_div (by positivity)).mpr h) (by linarith only [hp])
    · have h' := le_of_not_ge h
      rw [max_eq_right h',min_eq_right]
      exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr h') (by linarith only [hp])
  have hSum : (∑ i ∈ range N, g ((i : ℝ)+1)) ≤ ∫ x in (0 : ℝ)..(N : ℝ), g x := by
    have he := intervalIntegral.sum_integral_adjacent_intervals (n := N) (μ := volume) (f := g)
      (a := fun i : ℕ => (i : ℝ)) (fun k _ => hCont.intervalIntegrable _ _)
    norm_num only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at he
    rw [← he]
    apply sum_le_sum
    intro i _
    have hI : (i : ℝ) ≤ (i : ℝ)+1 := by linarith
    have HH := intervalIntegral.integral_mono_on (μ := volume) hI
      (intervalIntegrable_const (c := g ((i : ℝ)+1))) (hCont.intervalIntegrable _ _)
      (fun x hx => hAnti hx.2)
    rw [intervalIntegral.integral_const] at HH
    rw [show (i : ℝ)+1-(i : ℝ) = 1 by ring,one_smul] at HH
    exact_mod_cast HH
  simp_rw [hG]
  refine hSum.trans ?_
  have hSmall (x : ℝ) (hx : x ≤ s) : g x = 1 := by simp [g,max_eq_left hx,hs.ne']
  by_cases h : (N : ℝ) ≤ s
  · have hE : (∫ x in (0 : ℝ)..(N : ℝ), g x) = N := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => by
        rw [uIcc_of_le (Nat.cast_nonneg (α := ℝ) N)] at hx
        exact hSmall x (hx.2.trans h))]
      simp
    have H : 0 ≤ 1/(p-1)*s := by positivity
    rw [hE]
    linarith only [h,H]
  · have hN : s ≤ (N : ℝ) := le_of_not_ge h
    have he : (∫ x in (0 : ℝ)..s, g x) = s := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => by
        rw [uIcc_of_le hs.le] at hx
        exact hSmall x hx.2)]
      simp
    have hTail : (∫ x in s..(N : ℝ), g x) ≤ s/(p-1) := by
      have hpow (x : ℝ) (hx : x ∈ [[s,(N : ℝ)]]) : g x = s^p*x^(-p) := by
        rw [uIcc_of_le hN] at hx
        rw [show g x = (s/x)^p by simp [g,max_eq_right hx.1],
          Real.div_rpow hs.le (hs.le.trans hx.1), Real.rpow_neg (hs.le.trans hx.1),div_eq_mul_inv]
      rw [intervalIntegral.integral_congr hpow,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith only [hp],by
          rw [uIcc_of_le hN]; exact fun H => hs.not_ge H.1⟩)]
      have hD : 0 < p-1 := by linarith only [hp]
      have hE : s^p * s^(-p+1) = s := by
        rw [← Real.rpow_add hs,show p+(-p+1)=1 by ring,Real.rpow_one]
      have hF : 0 ≤ s^p*(N : ℝ)^(-p+1) := by positivity
      have H : s^p * (((N : ℝ)^(-p+1)-s^(-p+1))/(-p+1)) =
          (s^p*s^(-p+1)-s^p*(N : ℝ)^(-p+1))/(p-1) := by
        have hE' : -p+1 = -(p-1) := by ring
        rw [hE']
        field_simp [hD.ne']
        <;> ring
      rw [H,hE]
      exact div_le_div_of_nonneg_right (by linarith only [hF]) hD.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hCont.intervalIntegrable 0 s) (hCont.intervalIntegrable s (N : ℝ)),he]
    linarith only [hTail,show s+s/(p-1) = (1+1/(p-1))*s by ring]

end WindowRanks
