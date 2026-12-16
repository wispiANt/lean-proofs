module

public import Dow.Imports

@[expose] public section

/-! Simultaneous growth estimates used in the transition window. -/

open Filter
namespace Dow

theorem eventually_log_power (C s : ℕ) :
    ∃ P : ℕ, ∀ p ≥ P, (C * Nat.log 2 p)^s < p := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt s (by norm_num : (1:ℝ) < 2)).const_mul
    ((C:ℝ)^s)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (by simp : (C:ℝ)^s * 0 < 1)))
  refine ⟨2^N,fun p hp => ?_⟩
  have h := hN _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hp)
  change (C:ℝ)^s * ((Nat.log 2 p : ℝ)^s / 2^(Nat.log 2 p)) < 1 at h
  rw [← mul_div_assoc, ← mul_pow, div_lt_iff₀ (by positivity),one_mul] at h
  refine lt_of_lt_of_le ?_ (Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hp)))
  exact_mod_cast h

private theorem iterated_log_estimate (g : ℕ) (hg : 2 ≤ g) :
    Nat.log 2 (1+80016*(g*g^20))+1 ≤ 60 * Nat.log 2 g := by
  have hm := Nat.lt_pow_succ_log_self (by decide : 1 < 2) g
  have hn : 1 ≤ Nat.log 2 g := Nat.le_log_of_pow_le (by decide) hg
  have h : 1+80016*(g*g^20) ≤ 2^(17 + (Nat.log 2 g+1)*21) := by
    rw [pow_add,pow_mul,← pow_succ']
    change 1+80016*g^21 ≤ 2^17*(2^(Nat.log 2 g).succ)^21
    have hh := Nat.pow_le_pow_left hm.le 21
    have : 0 < g^21 := by positivity
    omega
  have hh := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at hh
  omega

theorem threshold_growth (r C s : ℕ) :
    ∃ P : ℕ, ∀ p ≥ P, let g := Nat.log 2 p
      10^1550*(r+1)^2 ≤ g ∧
      100000 * (100*r+21000*r*((40008*r+1)*(Nat.log 2 (1+80016*(g*g^20))+1))) ≤ g ∧
      (C*g)^s < p ∧ 5^(10^1550*r) < p := by
  let K := 100000 * (100*r+21000*r*((40008*r+1)*60))
  obtain ⟨M,hM⟩ := eventually_log_power K 1
  obtain ⟨N,hN⟩ := eventually_log_power C s
  refine ⟨max (2^(max (10^1550*(r+1)^2) (max M 2))) (max N (5^(10^1550*r)+1)),
    fun p hp => ?_⟩
  obtain ⟨hg,hp⟩ := max_le_iff.mp hp
  obtain ⟨hN',hf⟩ := max_le_iff.mp hp
  obtain ⟨hr,hg⟩ := max_le_iff.mp (Nat.le_log_of_pow_le (by decide : 1 < 2) hg)
  obtain ⟨hM',hg⟩ := max_le_iff.mp hg
  refine ⟨hr,?_,hN _ hN',hf⟩
  let g := Nat.log 2 p
  have hb := hM g hM'
  rw [pow_one] at hb
  have hn : 1 ≤ Nat.log 2 g := Nat.le_log_of_pow_le (by decide) hg
  have he := iterated_log_estimate g hg
  apply le_trans _ hb.le
  unfold K
  rw [mul_assoc 100000, add_mul (100*r), mul_assoc (21000*r), mul_assoc (40008*r+1)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_right _ hn)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)))

theorem binary_log_bounds (p : ℕ) :
    (Nat.log 2 p : ℝ) ≤ Real.logb 2 p ∧
    (Nat.log 2 (Nat.log 2 p) : ℝ) ≤ Real.logb 2 ⌈Real.logb 2 p⌉₊ := by
  have h : (Nat.log 2 p : ℝ) ≤ Real.logb 2 p := by simpa using Real.natLog_le_logb p 2
  refine ⟨h,?_⟩
  have hn : Nat.log 2 p ≤ ⌈Real.logb 2 p⌉₊ := by exact_mod_cast h.trans (Nat.le_ceil _)
  apply le_trans (Nat.cast_le.mpr (Nat.log_mono_right hn))
  simpa using Real.natLog_le_logb ⌈Real.logb 2 p⌉₊ 2

end Dow
