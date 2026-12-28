module

public import Joined.Short.WeightedGap

@[expose] public section

/-! The bad event of §30 has an exponentially small probability. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

open Classical in
/-- Markov's inequality for a two-sided exponential moment. -/
theorem tail_of_mgf {Ω' : Type*} (S : Finset Ω') (X : Ω' → ℝ) {s v y : ℝ} (hs : 0 ≤ s)
    (h₁ : expectation S (fun x => Real.exp (s * X x)) ≤ Real.exp v)
    (h₂ : expectation S (fun x => Real.exp (-s * X x)) ≤ Real.exp v) :
    expectation S (fun x => if y < |X x| then (1 : ℝ) else 0) ≤ 2 * Real.exp (v - s * y) := by
  have h : expectation S (fun x => if y < |X x| then (1 : ℝ) else 0) ≤
      expectation S (fun x => Real.exp (-(s * y)) * Real.exp (s * X x) +
        Real.exp (-(s * y)) * Real.exp (-s * X x)) := by
    refine expectation_mono _ fun x _ => ?_
    split_ifs with hx
    · rw [← Real.exp_add, ← Real.exp_add]
      rcases lt_abs.mp hx with h | h
      · have := Real.one_le_exp (show 0 ≤ -(s * y) + s * X x by
          have := mul_le_mul_of_nonneg_left h.le hs; linarith)
        linarith [Real.exp_pos (-(s * y) + -s * X x)]
      · have := Real.one_le_exp (show 0 ≤ -(s * y) + -s * X x by
          have := mul_le_mul_of_nonneg_left h.le hs; linarith)
        linarith [Real.exp_pos (-(s * y) + s * X x)]
    · positivity
  rw [expectation_add, expectation_const_mul, expectation_const_mul] at h
  refine h.trans ?_
  have e : Real.exp (v - s * y) = Real.exp (-(s * y)) * Real.exp v := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-(s * y))).le
  have := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(s * y))).le
  linarith

variable {a : Parameters} {b : Split a} {q : PrecisionScore a.n} {D : Family a.n}
  {M L : ℕ} {Ω C c E : ℝ}

/-- The two sampling fractions of the central row are at most `ρ`. -/
def Fractions (b : Split a) (ρ : ℝ) : Prop :=
  b.K ≤ b.m ∧ b.g ≤ b.N ∧ (b.K : ℝ) / b.m ≤ ρ ∧ (b.g : ℝ) / b.N ≤ ρ

open Classical in
theorem central_tail (h : RecoveryFacts b q D M L Ω C c E) {ρ : ℝ} (hf : Fractions b ρ)
    {s y : ℝ} (hs : 0 ≤ s) (hsC : s * C ≤ 1) :
    expectation (univ : Finset (ChainOrders b))
      (fun o => if y < |centralScore q o| then (1 : ℝ) else 0) ≤
      2 * Real.exp (s^2 * (ρ * ∑ x, (q.coeff x)^2) - s * y) := by
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hf
  refine tail_of_mgf _ _ hs (central_mgf h.hm f₁ f₂ h.score f₃ f₄ (by rwa [abs_of_nonneg hs])) ?_
  have := central_mgf h.hm f₁ f₂ h.score f₃ f₄ (s := -s) (by rwa [abs_neg, abs_of_nonneg hs])
  rwa [neg_sq] at this

open Classical in
theorem change_tail (h : RecoveryFacts b q D M L Ω C c E) {j : ℤ} (hj₀ : -(M : ℤ) ≤ j)
    (hj₁ : j ≤ L) {s y : ℝ} (hs : 0 ≤ s) (hsC : s * C ≤ 1) :
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      if y < |score q.coeff ((chainOfOrders o).row j) - centralScore q o| then (1 : ℝ) else 0) ≤
      2 * Real.exp (s^2 * (2 * M * C^2) - s * y) := by
  have hLM := h.clip_L
  have h0 : Feasible b 0 := h.feasible_clip 0 (by omega) (by omega)
  have hj := h.feasible_clip j hj₀ hj₁
  have hs' : |s| * C ≤ 1 := by rwa [abs_of_nonneg hs]
  have hs'' : |-s| * C ≤ 1 := by rwa [abs_neg]
  have mono (l : ℕ) (hl : l ≤ M) : Real.exp (s^2 * (2 * l * C^2)) ≤
      Real.exp (s^2 * (2 * M * C^2)) := by
    have : (l : ℝ) ≤ M := by exact_mod_cast hl
    gcongr
  rcases le_total 0 j with hp | hn
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hp
    have hj' : Feasible b (0 + l) := by rwa [zero_add, ← hl]
    have e : j = 0 + (l : ℤ) := by omega
    have h₁ := (change_mgf h.hm h.score h0 hj' hs').trans (mono l (by omega))
    have h₂ := change_mgf h.hm h.score h0 hj' hs''
    rw [neg_sq] at h₂
    rw [e]
    exact tail_of_mgf _ _ hs h₁ (h₂.trans (mono l (by omega)))
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    have e : (0 : ℤ) = j + l := by omega
    have hj' : Feasible b (j + l) := by rwa [← e]
    have h₁ := (change_mgf h.hm h.score hj hj' hs').trans (mono l (by omega))
    have h₂ := change_mgf h.hm h.score hj hj' hs''
    rw [neg_sq] at h₂
    have := tail_of_mgf (y := y) _ _ hs h₁ (h₂.trans (mono l (by omega)))
    rw [← e] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext o
    rw [abs_sub_comm]
    rfl

open Classical in
/-- Probability of the complement of the good event. -/
theorem bad_probability (h : RecoveryFacts b q D M L Ω C c E) {ρ : ℝ} (hf : Fractions b ρ)
    {s s' : ℝ} (hs : 0 ≤ s) (hsC : s * C ≤ 1) (hs' : 0 ≤ s') (hsC' : s' * C ≤ 1) :
    expectation (univ : Finset (ChainOrders b)) (fun o => if Good b q M L o then (0 : ℝ) else 1) ≤
      (2 * M + 1) * (2 * Real.exp (s^2 * (2 * M * C^2) - s * b.P ^ (3/5 : ℝ))) +
      2 * Real.exp (s'^2 * (ρ * ∑ x, (q.coeff x)^2) - s' * (L / 4)) := by
  let I := Icc (-(M : ℤ)) L
  let R := b.P ^ (3/5 : ℝ)
  have hpt (o : ChainOrders b) : (if Good b q M L o then (0 : ℝ) else 1) ≤
      (∑ j ∈ I, if R < |score q.coeff ((chainOfOrders o).row j) - centralScore q o|
        then (1 : ℝ) else 0) + (if (L : ℝ) / 4 < |centralScore q o| then (1 : ℝ) else 0) := by
    have h₁ : 0 ≤ ∑ j ∈ I, (if R < |score q.coeff ((chainOfOrders o).row j) - centralScore q o|
        then (1 : ℝ) else 0) := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases ho : Good b q M L o
    · rw [if_pos ho]
      split_ifs <;> linarith
    · rw [if_neg ho]
      by_cases hZ : (L : ℝ) / 4 < |centralScore q o|
      · rw [if_pos hZ]; linarith
      · rw [if_neg hZ, add_zero]
        have : ∃ j ∈ I, R < |score q.coeff ((chainOfOrders o).row j) - centralScore q o| := by
          by_contra! hn
          exact ho ⟨fun j h₁ h₂ => hn j (mem_Icc.mpr ⟨h₁, h₂⟩), not_lt.mp hZ⟩
        obtain ⟨j, hj, hjR⟩ := this
        have := single_le_sum (f := fun j : ℤ =>
          if R < |score q.coeff ((chainOfOrders o).row j) - centralScore q o| then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hj
        simpa only [if_pos hjR] using this
  refine (expectation_mono _ fun o _ => hpt o).trans ?_
  rw [expectation_add, expectation_sum]
  refine add_le_add ?_ (central_tail h hf hs' hsC')
  calc
    _ ≤ ∑ _j ∈ I, 2 * Real.exp (s^2 * (2 * M * C^2) - s * R) :=
      sum_le_sum fun j hj => change_tail h (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hs hsC
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hLM := h.clip_L
      have : I.card ≤ 2 * M + 1 := by
        rw [Int.card_Icc]; omega
      exact_mod_cast this

end WindowShort
