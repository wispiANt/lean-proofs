module

public import CrossBiased.ExampleFinite

@[expose] public section

/- Exponential bound uniform over both budgets. -/
open Finset
namespace CrossBiased
variable {p q z a : ℝ}

theorem mgf_bound (m i : ℕ) (hp : 0 < p) (hp' : p < 1/2) (ha : 1 ≤ a) :
    0 ≤ H m p i ∧ H m p i * a^(m-i) ≤ (p*a+(1-p))^m := by
  have ha' : 0 < a := by linarith
  constructor
  · apply sum_nonneg
    intro k _
    split
    · exact bin_nonneg _ _ hp hp'
    · exact le_rfl
  rw [H,sum_mul,add_pow]
  apply sum_le_sum
  intro k _
  have hn := bin_nonneg m k hp hp'
  unfold bin atom at hn
  rw [mul_pow]
  split
  · rename_i hk
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ha (show m-i ≤ k by omega)) hn
    unfold atom
    linarith only [he]
  · rw [zero_mul]
    linarith only [mul_nonneg hn (pow_nonneg ha'.le k)]

theorem block_decay (t i j : ℕ) (b : Bias p q) (hz : z = max p q) :
    bp t p q i j ≤ (4*z*(1-z))^(t+i+j) := by
  have hp : p ≤ z := hz.symm ▸ le_max_left _ _
  have hq : q ≤ z := hz.symm ▸ le_max_right _ _
  have hz' : z < 1/2 := by rw [hz]; exact max_lt b.hp' b.hq'
  have hpos := b.hp.trans_le hp
  have hZ : 0 < 1-z := by linarith
  let a := (1-z)/z
  have ha : 1 ≤ a := (le_div_iff₀ hpos).mpr (by linarith)
  have ha' : 0 < a := by linarith
  let m := t+i+j
  have aux (x : ℝ) (hx : 0 < x) (hx' : x < 1/2) (h : x ≤ z) (r : ℕ) :
      0 ≤ H m x r ∧ H m x r * a^(m-r) ≤ (2*(1-z))^m := by
    obtain ⟨h₁,h₂⟩ := mgf_bound m r hx hx' ha
    have hX : 0 < 1-x := by linarith
    refine ⟨h₁,h₂.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
    have e : z*a = 1-z := by unfold a; field_simp
    nlinarith
  obtain ⟨h₁,h₂⟩ := aux p b.hp b.hp' hp i
  obtain ⟨h₃,h₄⟩ := aux q b.hq b.hq' hq j
  have h := mul_le_mul h₂ h₄ (mul_nonneg h₃ (by positivity)) (by positivity)
  rw [mul_mul_mul_comm,← pow_add,← mul_pow] at h
  have e : 2*(1-z)*(2*(1-z)) = 4*z*(1-z)*a := by unfold a; field_simp; ring
  rw [e,mul_pow] at h
  apply le_of_mul_le_mul_right _ (pow_pos ha' m)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (show m ≤ m-i+(m-j) by
    unfold m; omega)) (mul_nonneg h₁ h₃)).trans h

theorem unrestricted_maximum (b : Bias p q) (t : ℕ) :
    ∃ w, IsGreatest (unrestricted t p q) w := by
  let z := max p q
  have hp : p ≤ z := le_max_left _ _
  have hz : z < 1/2 := max_lt b.hp' b.hq'
  have hpos := b.hp.trans_le hp
  have hZ : 0 < 1-z := by linarith
  have h₀ : 0 ≤ 4*z*(1-z) := by positivity
  have h₁ : 4*z*(1-z) < 1 := by nlinarith
  have hH (x : ℝ) : H t x 0 = x^t := by
    unfold H
    rw [sum_eq_single_of_mem t (by simp)]
    · simp [atom]
    · intro i hi hne
      simp only [mem_range] at hi
      rw [if_neg (by omega)]
  have hstar : 0 < bp t p q 0 0 := by
    simp only [bp,Nat.add_zero,Nat.cast_zero,hH]
    exact mul_pos (pow_pos b.hp _) (pow_pos b.hq _)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hstar h₁
  obtain ⟨w,hw⟩ := blocks_max (Nat.le_add_right t N) p q
  refine ⟨w,?_,?_⟩
  · obtain ⟨i,j,_,he⟩ := hw.1
    exact ⟨i,j,he⟩
  · rintro _ ⟨i,j,rfl⟩
    by_cases h : t+i+j ≤ t+N
    · exact hw.2 ⟨i,j,h,rfl⟩
    apply (block_decay t i j b (show z = max p q from rfl)).trans
    exact (pow_le_pow_of_le_one h₀ h₁.le (show N ≤ t+i+j by omega)).trans
      (hN.le.trans (hw.2 ⟨0,0,by omega,rfl⟩))
end CrossBiased
