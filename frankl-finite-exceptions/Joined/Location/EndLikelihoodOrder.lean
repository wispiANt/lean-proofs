module

public import Joined.Location.EndCentralSlope

@[expose] public section

namespace Location

open Finset

/-- The left likelihood is decreasing through the feasible support
and stays zero once the prescribed zeros no longer fit. -/
theorem left_likelihood_antitone (L B d i : ℕ) (_hi : i ≤ B) :
    Antitone (fun k => leftEndLikelihood L B d i (min B k)) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hB : k < B
  · rw [min_eq_right hB.le,min_eq_right (Nat.succ_le_of_lt hB)]
    by_cases hk : k < B-i
    · have h := left_end_likelihood_step L B d i k hk
      have hN : 0 ≤ leftEndLikelihood L B d i k := by unfold leftEndLikelihood; positivity
      have hD : 0 < (B:ℝ)-k := sub_pos.mpr (by exact_mod_cast hB)
      have hh := mul_nonneg (div_nonneg (by positivity : 0 ≤ (i:ℝ)) hD.le) hN
      linarith only [h,hh]
    · have hZero : (B-i).choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hN : 0 ≤ leftEndLikelihood L B d i k := by unfold leftEndLikelihood; positivity
      simp only [leftEndLikelihood,hZero,Nat.cast_zero,zero_div,zero_mul]
      exact hN
  · rw [min_eq_left (by omega : B ≤ k),min_eq_left (by omega : B ≤ k+1)]

/-- The right likelihood increases through the full original rank
support. Extend it constantly beyond that support. -/
theorem right_likelihood_monotone (L B d i : ℕ) :
    Monotone (fun k => rightEndLikelihood L B d i (min B k)) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hB : k < B
  · rw [min_eq_right hB.le,min_eq_right (Nat.succ_le_of_lt hB)]
    have h := right_end_likelihood_step L B d i k hB
    have hN : 0 ≤ rightEndLikelihood L B d i k := by unfold rightEndLikelihood; positivity
    have hD : 0 < (B:ℝ)-k := sub_pos.mpr (by exact_mod_cast hB)
    have hh := mul_nonneg (div_nonneg (by positivity : 0 ≤ (i:ℝ)) hD.le) hN
    linarith only [h,hh]
  · rw [min_eq_left (by omega : B ≤ k),min_eq_left (by omega : B ≤ k+1)]

theorem left_end_likelihood_atom_jump (L B d i : ℕ) (hi : i < B) (hLd : d ≤ L-i) :
    ∀ k, 0 < k → k ≤ B →
      (i:ℝ)/B ≤ leftEndLikelihood L B d i 0-leftEndLikelihood L B d i k := by
  have hB : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hL : (0:ℝ) < (L-i).choose d := by exact_mod_cast Nat.choose_pos hLd
  have hR : 1 ≤ leftEndLikelihood L B d i 0 := by
    unfold leftEndLikelihood
    simp only [Nat.choose_zero_right,Nat.cast_one,div_one,mul_one,one_mul]
    exact (one_le_div hL).mpr (by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le L i))
  have hstep := left_end_likelihood_step L B d i 0 (by omega)
  simp only [Nat.cast_zero,sub_zero,zero_add] at hstep
  intro k hk hkb
  have hMono := left_likelihood_antitone L B d i hi.le (show 1 ≤ k by omega)
  dsimp only at hMono
  rw [min_eq_right (show 1 ≤ B by omega),min_eq_right hkb] at hMono
  nlinarith only [hstep,hMono,mul_le_mul_of_nonneg_left hR (div_nonneg
    (Nat.cast_nonneg (α:=ℝ) i) hB.le)]

theorem right_end_likelihood_atom_jump (L B d i : ℕ) (hB : 0 < B)
    (hR : (1:ℝ)/2 ≤ rightEndLikelihood L B d i 0) :
    ∀ k, 0 < k → k ≤ B →
      (i:ℝ)/(2*B) ≤ rightEndLikelihood L B d i k-rightEndLikelihood L B d i 0 := by
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hstep := right_end_likelihood_step L B d i 0 hB
  simp only [Nat.cast_zero,sub_zero,zero_add] at hstep
  intro k hk hkb
  have hMono := right_likelihood_monotone L B d i (show 1 ≤ k by omega)
  dsimp only at hMono
  rw [min_eq_right (show 1 ≤ B by omega),min_eq_right hkb] at hMono
  have he : (i:ℝ)/(2*B) = ((i:ℝ)/B)*(1/2) := by ring
  nlinarith only [hstep,hMono,he,mul_le_mul_of_nonneg_left hR (div_nonneg
    (Nat.cast_nonneg (α:=ℝ) i) hBr.le)]

end Location
