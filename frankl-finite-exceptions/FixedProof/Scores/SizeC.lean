module

public import FixedProof.Scores.SizeB
public import FixedProof.Last.Cutoff

@[expose] public section

/-! Lemma 44: one rank against the increment of `P ψ(j/P) + (h/v) j (j+1)`. -/
open Finset

namespace Last.Sc
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- one rank, up to the increment of `P ψ(j/P) + (h/v) j (j+1)` -/
theorem ratio_incr (c : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1) {i : ℝ} {j : ℤ} (hi : 1 ≤ i) (hj : |(j : ℝ)| ≤ i) (hi3 : i ^ 3 ≤ (m : ℝ) ^ 2)
    (hi1 : i ≤ m / (32 * r)) :
    |weight n d m (rank K j) / weight n d m K -
      ((√(m : ℝ) * psi (lam r n m) (j / √(m : ℝ)) + h / v r * (j * (j + 1))) -
       (√(m : ℝ) * psi (lam r n m) ((j - 1 : ℝ) / √(m : ℝ)) + h / v r * ((j - 1) * j)))| ≤ Csz r * Er m h η i := by
  have r3 := c.r3
  have m0 := c.m0'
  have h0 := c.hh
  have η0 := c.η0
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
  have W0 := c.W0
  have hi2 : i ≤ m / (16 * r) := hi1.trans (by gcongr; linarith)
  have key : ∃ e : ℝ, |e| ≤ 500 * r ^ 2 * (η * h * |(j : ℝ)| + |(j : ℝ)| ^ 3 / m ^ 2) ∧ 0 < weight n d m (rank K j) ∧
      Real.log (weight n d m (rank K j) / weight n d m K) = 2 * h * j / v r - lam r n m * (j : ℝ) ^ 2 / (2 * m) + e := by
    rcases le_total 0 j with h1 | h1
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      rw [rank_nat]
      push_cast at hj ⊢
      rw [Nat.abs_cast] at hj ⊢
      obtain ⟨a1, a2, a3⟩ := c.log_up (hj.trans hi2)
      have := weight_pos c.hdm a1 a2
      refine ⟨_, a3, this, ?_⟩
      rw [Real.log_div this.ne' W0.ne']; ring
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h1)
      obtain rfl : j = -(k : ℤ) := by omega
      rw [rank_neg]
      push_cast at hj ⊢
      rw [abs_neg, Nat.abs_cast] at hj ⊢
      have hkK : k ≤ K := by exact_mod_cast (hj.trans hi1).trans c.K_ge
      have a3 := c.log_down (hj.trans hi2) hkK
      have : 0 < weight n d m (K - k) := weight_pos c.hdm (by have := c.hm; have := c.hr; nlinarith [Nat.sub_le K k]) (by have := c.hKd; omega)
      refine ⟨_, a3, this, ?_⟩
      rw [Real.log_div this.ne' W0.ne']; ring
  obtain ⟨e, he, hw, hl⟩ := key
  have s1 := ratio_step c hP hi hj hi3 (div_pos hw W0) he hl
  have s2 := psi_step (c.lam_pos).le P0 hj hi
  rw [Real.sq_sqrt m0.le] at s2
  have s3 : 2 * lam r n m * i / m ≤ 10 ^ 7 / 2 * r ^ 4 * Real.exp (600 * r ^ 2) * Er m h η i := by
    have a1 : i / m ≤ Er m h η i := by
      unfold Er; have : 0 ≤ η * h * i + i ^ 3 / m ^ 2 + h ^ 2 * i ^ 2 + h * i ^ 3 / (m : ℝ) := by positivity
      linarith
    have a2 : (r : ℝ) ≤ r ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have a3 : 1 ≤ Real.exp (600 * (r : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    have a4 : (r : ℝ) ^ 4 ≤ r ^ 4 * Real.exp (600 * (r : ℝ) ^ 2) := le_mul_of_one_le_right (by positivity) a3
    calc _ = 2 * lam r n m * (i / m) := by ring
      _ ≤ 2 * (6 * r) * (i / m) := by gcongr; exact c.lam_le
      _ ≤ 10 ^ 7 / 2 * r ^ 4 * Real.exp (600 * r ^ 2) * (i / m) := by gcongr ?_ * _; rw [mul_assoc (10 ^ 7 / 2 : ℝ)]; linarith
      _ ≤ _ := by gcongr
  rw [show weight n d m (rank K j) / weight n d m K -
      ((√(m : ℝ) * psi (lam r n m) (j / √(m : ℝ)) + h / v r * (j * (j + 1))) -
       (√(m : ℝ) * psi (lam r n m) ((j - 1 : ℝ) / √(m : ℝ)) + h / v r * ((j - 1) * j))) =
      (weight n d m (rank K j) / weight n d m K - phi (lam r n m) (j / √(m : ℝ)) - 2 * h * j / v r) -
       (√(m : ℝ) * psi (lam r n m) (j / √(m : ℝ)) - √(m : ℝ) * psi (lam r n m) ((j - 1 : ℝ) / √(m : ℝ)) - phi (lam r n m) (j / √(m : ℝ))) by ring]
  refine (abs_sub _ _).trans ((add_le_add s1 (s2.trans s3)).trans_eq ?_)
  unfold Csz; ring

end Last.Sc
