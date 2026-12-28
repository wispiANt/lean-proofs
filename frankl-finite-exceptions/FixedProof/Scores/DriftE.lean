module

public import FixedProof.Last.WeightC
public import FixedProof.Last.Cutoff

@[expose] public section

/-! The shares of the labels that are moved between the ranks `0` and `j`. -/
open Finset
open scoped Pointwise BigOperators

namespace Last.Sc
variable {n m d K r t u : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the shares of the moved labels -/
theorem shares (c : Cut r n t u d m K h η F) {j : ℤ} (hj : |(j : ℝ)| ≤ m / (64 * r)) :
    rank K j ≤ m ∧ rank K j ≤ d ∧
    (K ≤ rank K j → ((rank K j - K : ℕ) : ℝ) / rank K j + ((rank K j - K : ℕ) : ℝ) / (n - m - (d - rank K j) : ℕ) ≤ 40 * r * |(j : ℝ)| / m) ∧
    (rank K j ≤ K → ((K - rank K j : ℕ) : ℝ) / (d - rank K j : ℕ) + ((K - rank K j : ℕ) : ℝ) / (m - rank K j : ℕ) ≤ 40 * r * |(j : ℝ)| / m) := by
  have r3 := c.r3
  have r0 : (0 : ℝ) < r := by linarith
  have m0 := c.m0'
  have K1 := c.K_ge
  have hN := c.hN
  have η1 := c.η1
  have η0 := c.η0
  have N0 := c.N0'
  have hh := c.hhη
  have rη := c.hη
  have Nm : (m : ℝ) / 2 ≤ n - m := by nlinarith
  have hKm : (r : ℝ) * K ≤ m := by have := c.hmr; have : (0 : ℝ) ≤ t := by positivity
                                   linarith [c.hmr]
  have K3 : (K : ℝ) ≤ m / 3 := by rw [le_div_iff₀ (by norm_num)]; nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have tu : ((t : ℝ) + u) / r ≤ (n - m) / 50 := by
    rw [div_le_iff₀ r0]
    refine c.tu_le.trans ?_
    have h1 : (1 + η) * (r * h) ≤ 2 * (1 / 100) := by
      refine mul_le_mul (by linarith) (le_trans (by gcongr) rη) (by have := c.hh; positivity) (by norm_num)
    calc _ ≤ 2 * (1 / 100) * ((n : ℝ) - m) := by gcongr
      _ ≤ (n - m) / 50 * r := by nlinarith
  have hdK := c.dKr
  have dK1 : (m : ℝ) / (2 * r) ≤ d - K := by
    rw [hdK]
    have : (m : ℝ) / (2 * r) ≤ (n - m) / r := by rw [div_le_div_iff₀ (by positivity) r0]; nlinarith
    have : 0 ≤ ((t : ℝ) + u) / r := by positivity
    linarith
  have dK2 : (d : ℝ) - K ≤ (n - m) / 2 := by
    rw [hdK]
    have : ((n : ℝ) - m) / r ≤ (n - m) / 3 := by gcongr
    linarith
  have j0 := abs_nonneg (j : ℝ)
  have jm : |(j : ℝ)| / (m / (32 * r)) = 32 * r * |(j : ℝ)| / m := by field_simp
  have rj : r * |(j : ℝ)| / m ≥ 0 := by positivity
  rcases le_total 0 j with hj0 | hj0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    simp only [Int.cast_natCast, Nat.abs_cast] at *
    rw [rank_nat]
    have k1 : (k : ℝ) ≤ m / 192 := hj.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    have a1 : K + k ≤ m := by have : ((K + k : ℕ) : ℝ) ≤ m := by push_cast; linarith
                              exact_mod_cast this
    have k2 : (k : ℝ) ≤ d - K := hj.trans (le_trans (by gcongr; linarith) dK1)
    have a2 : K + k ≤ d := by have : ((K + k : ℕ) : ℝ) ≤ d := by push_cast; linarith
                              exact_mod_cast this
    have hn := c.hdm
    refine ⟨a1, a2, fun _ => ?_, fun h => ?_⟩
    · have e2 : ((n - m - (d - (K + k)) : ℕ) : ℝ) = n - m - (d - (K + k)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [e2, Nat.add_sub_cancel_left]
      have b1 : (k : ℝ) / ((K + k : ℕ) : ℝ) ≤ 32 * r * k / m := by
        rw [← jm]; push_cast; gcongr; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have b2 : (k : ℝ) / (n - m - (d - (K + k))) ≤ k / (m / 4) := by gcongr; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have b3 : (k : ℝ) / (m / 4) ≤ 4 * ((r : ℝ) * k / m) := by
        rw [show (k : ℝ) / (m / 4) = 4 * (1 * k / m) by field_simp]; gcongr; linarith
      calc _ ≤ 32 * (r : ℝ) * k / m + 4 * ((r : ℝ) * k / m) := add_le_add b1 (b2.trans b3)
        _ = 36 * ((r : ℝ) * k / m) := by ring
        _ ≤ 40 * ((r : ℝ) * k / m) := by gcongr; norm_num
        _ = _ := by ring
    · obtain rfl : k = 0 := by omega
      simp
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hj0)
    obtain rfl : j = -(k : ℤ) := by omega
    simp only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast] at *
    clear hj0 hk
    rw [rank_neg]
    have kK : k ≤ K := by
      have : (k : ℝ) ≤ K := hj.trans (le_trans (by gcongr; norm_num) K1)
      exact_mod_cast this
    have Km : K ≤ m := by have : (K : ℝ) ≤ m := by linarith
                          exact_mod_cast this
    have hKd := c.hKd
    refine ⟨by omega, by omega, fun h => ?_, fun _ => ?_⟩
    · obtain rfl : k = 0 := by omega
      simp
    · have e1 : ((d - (K - k) : ℕ) : ℝ) = d - K + k := by rw [Nat.cast_sub (by omega), Nat.cast_sub kK]; ring
      have e2 : ((m - (K - k) : ℕ) : ℝ) = m - K + k := by rw [Nat.cast_sub (by omega), Nat.cast_sub kK]; ring
      rw [e1, e2, show K - (K - k) = k by omega]
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have b1 : (k : ℝ) / (d - K + k) ≤ k / (m / (2 * r)) := by gcongr; linarith
      have b2 : (k : ℝ) / (m - K + k) ≤ k / (m / 2) := by gcongr; linarith
      have b3 : (k : ℝ) / (m / 2) ≤ 2 * ((r : ℝ) * k / m) := by
        rw [show (k : ℝ) / (m / 2) = 2 * (1 * k / m) by field_simp]; gcongr; linarith
      have b4 : (k : ℝ) / (m / (2 * r)) = 2 * ((r : ℝ) * k / m) := by field_simp
      calc _ ≤ 2 * ((r : ℝ) * k / m) + 2 * ((r : ℝ) * k / m) := add_le_add (b1.trans_eq b4) (b2.trans b3)
        _ ≤ 40 * ((r : ℝ) * k / m) := by
            have h9 : 0 ≤ (r : ℝ) * k / m := by positivity
            linarith
        _ = _ := by ring

end Last.Sc
