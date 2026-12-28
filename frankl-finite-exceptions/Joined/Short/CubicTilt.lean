module

public import Joined.Short.Summary

@[expose] public section

/-! §27.1(a), the tilt of one part, with the reviewer's repair: the weights
`1 + A (k/κ) (y₋)²` on `N ≈ r/1000` marks. Here `κ` is the inside size `K` for both parts and
`k` is the size of the part, `K` or `g`. -/

open Finset Window LastTools
open scoped BigOperators

namespace WindowShort

/-- The negative part of `y`. -/
noncomputable def negPart {n : ℕ} (y : Fin n → ℝ) (x : Fin n) : ℝ := max 0 (-y x)

theorem negPart_facts {n : ℕ} {U : ℝ} (hU : 0 ≤ U) (y : Fin n → ℝ) (x : Fin n) (h : -U ≤ y x) :
    0 ≤ negPart y x ∧ negPart y x ≤ U ∧ (negPart y x)^2 ≤ (y x)^2 ∧
      (negPart y x)^2 * |y x| = (negPart y x)^3 ∧ ((negPart y x)^2 ≠ 0 → y x < 0) := by
  unfold negPart
  rcases le_total 0 (y x) with h₀ | h₀
  · rw [max_eq_left (by linarith)]
    exact ⟨le_rfl, hU, by simpa using sq_nonneg (y x), by simp, by simp⟩
  · rw [max_eq_right (by linarith)]
    refine ⟨by linarith, by linarith, by simp, by rw [abs_of_nonpos h₀]; ring, fun h' => ?_⟩
    exact lt_of_le_of_ne h₀ fun e => h' (by rw [e]; simp)

set_option maxHeartbeats 1000000 in
theorem cubic_tilt {n : ℕ} (P : Row n) (hP : P.Nonempty) (y : Fin n → ℝ)
    (hy : ∑ x ∈ P, y x = 0) {r k N : ℕ} {A κ U V : ℝ} (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hU : 1 ≤ U)
    (hk : 1 ≤ k) (hr : 0 < r) (hm₁ : (r : ℝ) * k ≤ 3 * P.card) (hm₂ : (P.card : ℝ) ≤ 4 * r * k)
    (hyU : ∀ x, -U ≤ y x) (hsq : ∑ x ∈ P, (y x)^2 ≤ V) (hV : A * V ≤ r * κ)
    (hUκ : 6 * A * U^2 ≤ κ) (hN₀ : 1 ≤ N) (hNP : N ≤ P.card)
    (hN₁ : (N : ℝ) ≤ r / 1000) (hN₂ : r / 2000 ≤ (N : ℝ)) :
    let w x := 1 + A * k / κ * (negPart y x)^2
    let Q := (∑ x ∈ P, (negPart y x)^3) / (r * κ)
    PartTilt P r w N 1 (Real.sqrt (36 * A^2 * U * Q / κ)) ∧
      A * Q / 16000 ≤ -(∑ x ∈ P, y x * wincl P w N {x}) / r := by
  intro w Q
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hk₀ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hκ₀ : 0 < κ := by linarith
  have hA₀ : 0 < A := by linarith
  have hU₀ : 0 ≤ U := by linarith
  have hc₀ : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have fac x := negPart_facts hU₀ y x (hyU x)
  have hl : 0 ≤ A * k / κ := by positivity
  have hQ₀ : 0 ≤ ∑ x ∈ P, (negPart y x)^3 := sum_nonneg fun x _ => pow_nonneg (fac x).1 3
  have hQ : 0 ≤ Q := by positivity
  have hdens : ((N : ℝ) + r) / P.card ≤ 6 / k := by
    rw [div_le_div_iff₀ hc₀ hkp]; nlinarith
  have hdens₀ : 0 ≤ ((N : ℝ) + r) / P.card := by positivity
  have hww (x) : w x - 1 = A * k / κ * (negPart y x)^2 := by dsimp only [w]; ring
  refine ⟨⟨fun x _ => ?_, fun x _ z _ => ?_, ?_⟩, ?_⟩
  · have : 0 ≤ A * k / κ * (negPart y x)^2 := by positivity
    simp only [w, div_one]; linarith
  · have e : w x - w z = A * k / κ * ((negPart y x)^2 - (negPart y z)^2) := by
      dsimp only [w]; ring
    have h₁ : |(negPart y x)^2 - (negPart y z)^2| ≤ U^2 := by
      have a₁ := pow_le_pow_left₀ (fac x).1 (fac x).2.1 2
      have a₂ := pow_le_pow_left₀ (fac z).1 (fac z).2.1 2
      exact abs_le.mpr ⟨by linarith [sq_nonneg (negPart y x)],
        by linarith [sq_nonneg (negPart y z)]⟩
    calc
      _ ≤ 6 / (k : ℝ) * (A * k / κ * U^2) := by
        rw [e, abs_mul, abs_of_nonneg hl]; gcongr
      _ = 6 * A * U^2 / κ := by field_simp
      _ ≤ 1 := (div_le_one hκ₀).mpr hUκ
  · simp only [hww, mul_pow, ← mul_sum]
    have h₄ : ∑ x ∈ P, ((negPart y x)^2)^2 ≤ U * ∑ x ∈ P, (negPart y x)^3 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_right (fac x).2.1 (pow_nonneg (fac x).1 3)
      linarith [show ((negPart y x)^2)^2 = negPart y x * (negPart y x)^3 by ring]
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (6 / (k : ℝ))^2 * ((A * k / κ)^2 * (U * ∑ x ∈ P, (negPart y x)^3)) := by gcongr
      _ = _ := by dsimp only [Q]; field_simp; ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN₀
    rw [add_comm 1 j] at *
    push_cast at hN₁ hN₂
    let W := ∑ x ∈ P, w x
    have hW₁ : (P.card : ℝ) ≤ W := by
      have : ∑ _x ∈ P, (1 : ℝ) ≤ W := sum_le_sum fun x _ => by
        have : 0 ≤ A * k / κ * (negPart y x)^2 := by positivity
        dsimp only [w]; linarith
      simpa using this
    have hW₀ : 0 < W := by linarith
    have hW₂ : W ≤ 5 * (r * k) := by
      have h₁ : ∑ x ∈ P, (negPart y x)^2 ≤ V := (sum_le_sum fun x _ => (fac x).2.2.1).trans hsq
      have h₂ : W = P.card + A * k / κ * ∑ x ∈ P, (negPart y x)^2 := by
        dsimp only [W, w]; rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      have h₃ : A * k / κ * ∑ x ∈ P, (negPart y x)^2 ≤ r * k := by
        calc _ ≤ A * k / κ * V := mul_le_mul_of_nonneg_left h₁ hl
          _ = A * V * (k / κ) := by ring
          _ ≤ r * κ * (k / κ) := mul_le_mul_of_nonneg_right hV (by positivity)
          _ = _ := by field_simp
      rw [h₂]; linarith
    have hwe (x) : w x = 1 + (A / κ) * k * (negPart y x)^2 := by dsimp only [w]; ring
    have hB (x) (_ : x ∈ P) : 1 + (A / κ) * k * (negPart y x)^2 ≤ 2 * k := by
      have h₁ : (A / κ) * k * (negPart y x)^2 ≤ (A / κ) * k * U^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fac x).1 (fac x).2.1 2) (by positivity)
      have h₂ : (A / κ) * k * U^2 = A * U^2 / κ * k := by ring
      have h₃ : A * U^2 / κ ≤ 1 := by
        rw [div_le_one hκ₀]
        have : 0 ≤ A * U^2 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right h₃ hkp.le
      linarith
    have he : ((j : ℝ) + 1) * (2 * k) / (∑ x ∈ P, (1 + (A / κ) * k * (negPart y x)^2)) ≤ 1 / 8 := by
      simp only [← hwe]
      rw [div_le_iff₀ hW₀]
      have h₁ : ((j : ℝ) + 1) * (2 * k) ≤ r / 1000 * (2 * k) := by gcongr
      linarith
    have key := (WindowTree.markedGain_relative P y (fun x => (negPart y x)^2) j hP hy
      (fun x _ => sq_nonneg _) (fun x _ h => (fac x).2.2.2.2 h) (A / κ) k 1 1 (2 * k)
      (by positivity) hkp.le zero_le_one zero_le_one hNP hB (he.trans (by norm_num))).1
    unfold WindowTree.markedGain at key
    simp only [← hwe, (fac _).2.2.2.1] at key he
    have hgain : 0 ≤ ((j : ℝ) + 1) / W * (1 / 1 * (A / κ * k) * ∑ x ∈ P, (negPart y x)^3) := by
      positivity
    have h₄ : (5 / 8) * (((j : ℝ) + 1) / W * (1 / 1 * (A / κ * k) * ∑ x ∈ P, (negPart y x)^3)) ≤
        -∑ x ∈ P, y x * wincl P w (j + 1) {x} := by
      refine (mul_le_mul_of_nonneg_right ?_ hgain).trans (key.trans (le_of_eq ?_))
      · change _ ≤ 1 - 3 * (((j : ℝ) + 1) * (2 * k) / W)
        linarith
      · rw [← sum_neg_distrib, div_one, one_mul]
        exact sum_congr rfl fun x _ => by ring
    rw [le_div_iff₀ hr₀]
    refine le_trans ?_ h₄
    have h₅ : r / 2000 / (5 * (r * k)) ≤ ((j : ℝ) + 1) / W :=
      div_le_div₀ (by positivity) hN₂ hW₀ hW₂
    calc
      _ = 5 / 8 * (r / 2000 / (5 * (r * k)) * (1 / 1 * (A / κ * k) * ∑ x ∈ P, (negPart y x)^3)) := by
        dsimp only [Q]; field_simp; ring
      _ ≤ _ := by gcongr

end WindowShort
