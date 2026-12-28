module

public import Joined.PairProjectionFields

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The short window has enough room in either part for a uniform
geometric contraction of every field in the pair estimate. -/
theorem pair_hidden_field_part_room (n k M : ℕ)
    (hk : 6*(M+1) ≤ k) (hn : 9*k ≤ n) (i z j : ℤ)
    (hi : |i| ≤ (M : ℤ)) (hz : |z| ≤ 2*(M : ℤ)) (hj : |j| ≤ (M : ℤ)) :
    let a := ((k : ℤ)+i).toNat
    let b := (2*(k : ℤ)+z).toNat
    let c := ((k : ℤ)+j).toNat
    0 < a ∧ a+a ≤ n ∧ b ≤ n ∧ c ≤ n ∧
      a+1 ≤ b ∧ a+1+c ≤ n ∧ (k : ℝ)/2 ≤ a ∧
      (a : ℝ)/b ≤ 3/4 ∧ ((a : ℝ)/(n-c : ℕ))*((c : ℝ)/(n-a : ℕ)) ≤ 3/4 := by
  intro a b c
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  have ha : (a : ℤ) = (k : ℤ)+i := Int.toNat_of_nonneg (by omega)
  have hb : (b : ℤ) = 2*(k : ℤ)+z := Int.toNat_of_nonneg (by omega)
  have hc : (c : ℤ) = (k : ℤ)+j := Int.toNat_of_nonneg (by omega)
  have hak : k ≤ 2*a := by omega
  have hab : 4*a ≤ 3*b := by omega
  have hna : 2*a ≤ n-c := by omega
  have hnc : 2*c ≤ n-a := by omega
  have hHalf : (k : ℝ)/2 ≤ a := by
    have H : (k : ℝ) ≤ 2*a := by exact_mod_cast hak
    linarith
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,hHalf,?_,?_⟩
  · apply (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast (show 0 < b by omega))).mpr
    have H : 4*(a : ℝ) ≤ 3*b := by exact_mod_cast hab
    linarith
  · have hA : (a : ℝ)/(n-c : ℕ) ≤ 1/2 := by
      apply (div_le_iff₀ (show 0 < ((n-c : ℕ) : ℝ) by exact_mod_cast (show 0 < n-c by omega))).mpr
      have H : 2*(a : ℝ) ≤ ((n-c : ℕ) : ℝ) := by exact_mod_cast hna
      linarith
    have hC : (c : ℝ)/(n-a : ℕ) ≤ 1/2 := by
      apply (div_le_iff₀ (show 0 < ((n-a : ℕ) : ℝ) by exact_mod_cast (show 0 < n-a by omega))).mpr
      have H : 2*(c : ℝ) ≤ ((n-a : ℕ) : ℝ) := by exact_mod_cast hnc
      linarith
    exact (mul_le_mul hA hC (by positivity) (by norm_num : (0 : ℝ) ≤ 1/2)).trans (by norm_num)

end WindowRanks
