module

public import FixedProof.Step.Width

@[expose] public section

/-! **Lemma 35**: assumption (S) at a width close to `m`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r : ℕ}
namespace Cut

set_option maxHeartbeats 1600000 in
/-- **Lemma 35.** -/
theorem move_width (hr : 3 ≤ r) {ε : ℝ} (ε0 : 0 < ε) (hε : 1000000 * r * ε ≤ 1) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ε ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
    Cut r n t u d m K h η F → η ≤ κ → ∀ {m' K' : ℕ}, m' = t + r * K' → |(m' : ℝ) - m| * HH h m ^ 2 ≤ κ →
      Cut r n t u d m' K' h ε F ∧ weight n d m K ≤ 48 * Real.exp (2000 * r ^ 2) * weight n d m' K' ∧ HH h m' ≤ 2 * HH h m ∧ HH h m ≤ 2 * HH h m' := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have ε1 : ε ≤ 1 / 100 := by nlinarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ε / (144 * E ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < ω := by rw [hω]; positivity
  have EE : 1 ≤ E ^ 2 := one_le_pow₀ E1
  have wE : 9 * E ^ 2 * ω = ε / 16 := by rw [hω]; field_simp; norm_num
  have w1 : ω ≤ ε / 144 := by rw [hω]; gcongr; linarith
  have w4 : ω ^ 4 ≤ ω := by
    calc ω ^ 4 ≤ ω ^ 1 := pow_le_pow_of_le_one w0.le (by linarith) (by norm_num)
      _ = ω := pow_one _
  refine ⟨ω ^ 4, by positivity, by linarith, fun {n t u d m K h η F} c hη m' K' hm' hl => ?_⟩
  have m0 := c.m0'; have H0 := c.HH0; have η0 := c.η0; have hN := c.hN
  have hs : 1000000 * r * η ≤ 1 := le_trans (by gcongr; linarith) hε
  have lm : |(m' : ℝ) - m| ≤ ω ^ 4 * m := by
    have h1 : 1 / (m : ℝ) ≤ HH h m ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) c.P_le_HH 2
      rwa [div_pow, one_pow, Real.sq_sqrt m0.le] at this
    have h2 := (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans hl
    rwa [mul_one_div, div_le_iff₀ m0] at h2
  obtain ⟨l1, l2⟩ := abs_le.mp lm
  have hmn' : m' ≤ n := by have : (m' : ℝ) ≤ n := by nlinarith [c.η1]
                           exact_mod_cast this
  have diff := c.block_diff hs w0 (by linarith) hη hm' hl hmn'
  rw [← hE, wE] at diff
  have hKd := c.hKd; have hdm := c.hdm
  have hK'd : K' ≤ d := by
    by_contra h; push Not at h
    have : r * d < r * K' := Nat.mul_lt_mul_of_pos_left h (by omega)
    have := c.hu; omega
  have ch0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have bc := below_count (n := n) (d := d) c.mn hKd
  have bc' := below_count (n := n) (d := d) hmn' hK'd
  -- cardinalities
  have D1 : ((block n d m K \ block n d m' K').card : ℝ) ≤ ε / 16 * (block n d m K).card := by
    have : ((block n d m K \ block n d m' K').card : ℝ) / n.choose d ≤ pr n d (fun X => (X ∩ inside n m).card ≤ K ∧ K' < (X ∩ inside n m').card) := by
      classical
      unfold pr
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun X => ?_)) ch0.le
      simp only [block, ball, mem_sdiff, mem_filter, mem_univ, true_and, not_and, not_le]
      exact fun h1 => ⟨h1.1.1, h1.1.2, h1.2 h1.1.1⟩
    have h1 := this.trans diff
    rw [bc, ← mul_div_assoc, div_le_div_iff_of_pos_right ch0] at h1; exact h1
  have D2 : ((block n d m' K').card : ℝ) ≤ F.card := by
    exact_mod_cast c.largest _ (block_sized n d m' K') (block_feasible hm' hmn')
  have cl := c.close
  have s1 : (F.card : ℝ) ≤ (block n d m K).card + (symmDiff F (block n d m K)).card := by
    have : F.card ≤ (block n d m K).card + (symmDiff F (block n d m K)).card := by
      refine (card_le_card fun X hX => ?_).trans (card_union_le _ _)
      rw [mem_union, mem_symmDiff]; tauto
    exact_mod_cast this
  have s2 : ((symmDiff F (block n d m' K')).card : ℝ) ≤ (symmDiff F (block n d m K)).card + (symmDiff (block n d m K) (block n d m' K')).card := by
    have : (symmDiff F (block n d m' K')).card ≤ (symmDiff F (block n d m K)).card + (symmDiff (block n d m K) (block n d m' K')).card := by
      refine (card_le_card fun X hX => ?_).trans (card_union_le _ _)
      rw [mem_symmDiff] at hX; rw [mem_union, mem_symmDiff, mem_symmDiff]; tauto
    exact_mod_cast this
  have s3 : ((symmDiff (block n d m K) (block n d m' K')).card : ℝ) + (block n d m K).card = 2 * (block n d m K \ block n d m' K').card + (block n d m' K').card := by
    have h1 : (symmDiff (block n d m K) (block n d m' K')).card = (block n d m K \ block n d m' K').card + (block n d m' K' \ block n d m K).card :=
      card_union_of_disjoint disjoint_sdiff_sdiff
    have h2 := card_sdiff_add_card_inter (block n d m K) (block n d m' K')
    have h3 := card_sdiff_add_card_inter (block n d m' K') (block n d m K)
    rw [inter_comm] at h3
    exact_mod_cast (by omega : (symmDiff (block n d m K) (block n d m' K')).card + (block n d m K).card = 2 * (block n d m K \ block n d m' K').card + (block n d m' K').card)
  have s4 : ((block n d m K).card : ℝ) ≤ (block n d m' K').card + (block n d m K \ block n d m' K').card := by
    have h2 := card_sdiff_add_card_inter (block n d m K) (block n d m' K')
    have h3 := card_le_card (inter_subset_right : block n d m K ∩ block n d m' K' ⊆ _)
    exact_mod_cast (by omega : (block n d m K).card ≤ (block n d m' K').card + (block n d m K \ block n d m' K').card)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (block n d m K).card := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = (block n d m' K').card := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB] at D1 cl s1 s3 s4; rw [← hB'] at D2 s3 s4
  have half : B ≤ 2 * B' := by nlinarith
  have ηε : η ≤ ε / 100 := by linarith
  have c' : Cut r n t u d m' K' h ε F := by
    refine c.move_numbers (by linarith) (by nlinarith) (by linarith) hη hm' lm ?_
    rw [← hB']
    have e1 : ((symmDiff F (block n d m' K')).card : ℝ) ≤ (2 * η + ε / 8) * B := by linarith
    have e2 : (2 * η + ε / 8) * B ≤ (ε / 4) * B := by gcongr; linarith
    nlinarith
  have H1 := c.H_two (m' := m') (by nlinarith)
  refine ⟨c', ?_, H1, c'.H_two (m' := m) (by nlinarith)⟩
  have b1 := c.W_le_below hs
  have b2 := c'.below_le hε
  have H0' := c'.HH0
  rw [← mul_div_assoc, le_div_iff₀ H0'] at b2
  have b3 : below n d m K ≤ 2 * below n d m' K' := by
    rw [bc, bc', ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ ch0.le; rw [← hB, ← hB']; exact half
  have H2 := c'.H_two (m' := m) (by nlinarith)
  have b0 : 0 ≤ below n d m' K' := sum_nonneg fun _ _ => weight_nonneg _ _ _ _
  have b00 : 0 ≤ below n d m K := sum_nonneg fun _ _ => weight_nonneg _ _ _ _
  rw [← hE] at b1 ⊢
  calc _ ≤ E * HH h m * below n d m K := b1
    _ ≤ E * (2 * HH h m') * (2 * below n d m' K') := by gcongr
    _ = 4 * E * (below n d m' K' * HH h m') := by ring
    _ ≤ 4 * E * (12 * weight n d m' K') := by gcongr
    _ = _ := by ring

end Cut
end Last
