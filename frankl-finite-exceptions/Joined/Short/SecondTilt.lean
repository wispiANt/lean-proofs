module

public import Joined.Short.Summary

@[expose] public section

/-! The tilt of the second case of Lemma 28.1 on one part. -/

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowShort

/-- The bias on moderate coefficients, zero on the others. -/
noncomputable def cutBias {n : ℕ} (δ R : ℝ) (y : Fin n → ℝ) (x : Fin n) : ℝ :=
  if |y x| ≤ R then bias δ (y x) else 0

theorem cutBias_facts {n : ℕ} {δ R : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ R)
    (y : Fin n → ℝ) (x : Fin n) :
    cutBias δ R y x ≤ 1 - δ ∧ -(2 * R) ≤ cutBias δ R y x ∧
      |cutBias δ R y x| ≤ 2 * |y x| ∧ (cutBias δ R y x)^2 ≤ 4 * (y x)^2 ∧
      0 ≤ y x * cutBias δ R y x ∧ y x * cutBias δ R y x ≤ 2 * (y x)^2 := by
  unfold cutBias bias
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := abs_le.mp h
    rcases le_total 0 (y x) with hy | hy
    · have m₁ : 0 ≤ min (1 - δ) (2 * y x) := le_min (by linarith) (by linarith)
      have m₂ := min_le_right (1 - δ) (2 * y x)
      refine ⟨min_le_left _ _, by linarith, ?_, by nlinarith, mul_nonneg hy m₁, by nlinarith⟩
      rw [abs_of_nonneg m₁, abs_of_nonneg hy]; exact m₂
    · rw [min_eq_right (by linarith)]
      refine ⟨by linarith, by linarith, by rw [abs_mul, abs_two], by nlinarith, by nlinarith,
        by nlinarith⟩
  · refine ⟨by linarith, by linarith, by simp, by simp; positivity, by simp, by simp; positivity⟩

set_option maxHeartbeats 1000000 in
/-- All `N` designations of a part of rate `α'` are chosen with weights `1 - f`. -/
theorem second_tilt {n : ℕ} (P : Row n) (hP : P.Nonempty) (y : Fin n → ℝ)
    (hy : ∑ x ∈ P, y x = 0) {r N : ℕ} {A S V δ θ α α' B D : ℝ} (hA : 1 ≤ A) (hS : 1 ≤ S)
    (hV : 0 ≤ V) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 8)
    (hα : 0 < α) (hα' : 0 < α') (hdens : ((N : ℝ) + r) / P.card ≤ 4 * α)
    (hαS : 16 * α * (A * S) ≤ 1) (hαS' : 6 * α' * (A * S) ≤ θ)
    (hN₁ : (1 - θ) * (α' * P.card) ≤ N) (hN₂ : (N : ℝ) ≤ α' * P.card) (hNP : N ≤ P.card)
    (hsq : ∑ x ∈ P, (y x)^2 ≤ V * r * S^2) (hsmall : V * r * S^2 ≤ θ^2 * P.card)
    (hB : α * S^2 ≤ B) (hD : D = 1 / δ + 64 * V + 1) :
    let f := cutBias δ (A * S) y
    let w x := 1 - f x
    PartTilt P r w N D (D * B / S) ∧
      (1 - 3 * θ) * α' * (∑ x ∈ P, y x * f x) - 30 * θ * α' * ∑ x ∈ P, (y x)^2 ≤
        -(∑ x ∈ P, y x * wincl P w N {x}) := by
  intro f w
  have hAS : 1 ≤ A * S := by nlinarith
  have hS₀ : 0 < S := by linarith
  have hc₀ : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have fac := cutBias_facts hδ₀ hδ hAS y
  have hD₁ : 1 / δ ≤ D := by rw [hD]; linarith
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity) hD₁
  have hD₂ : 64 * V + 1 ≤ D := by rw [hD]; linarith [show 0 < 1 / δ by positivity]
  have hdens₀ : 0 ≤ ((N : ℝ) + r) / P.card := by positivity
  let Q := ∑ x ∈ P, (y x)^2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hfsq : ∑ x ∈ P, (f x)^2 ≤ 4 * Q := by
    dsimp only [Q]; rw [mul_sum]; exact sum_le_sum fun x _ => (fac x).2.2.2.1
  have hww (x) : (w x - 1)^2 = (f x)^2 := by dsimp only [w]; ring
  have hwpos (x) : δ ≤ w x := by dsimp only [w]; linarith [(fac x).1]
  have hwB (x) : w x ≤ 3 * (A * S) := by dsimp only [w]; linarith [(fac x).2.1]
  refine ⟨⟨fun x _ => ?_, fun x _ z _ => ?_, ?_⟩, ?_⟩
  · refine le_trans ?_ (hwpos x)
    rw [div_le_iff₀ hD₀]
    rw [div_le_iff₀ hδ₀] at hD₁; linarith
  · have h₁ : |w x - w z| ≤ 3 * (A * S) :=
      abs_le.mpr ⟨by linarith [hwpos x, hwB z], by linarith [hwpos z, hwB x]⟩
    calc
      _ ≤ 4 * α * (3 * (A * S)) := by gcongr
      _ ≤ 1 := by nlinarith [mul_pos hα (by linarith : 0 < A * S)]
      _ ≤ D := by linarith
  · simp only [hww]
    calc
      _ ≤ (4 * α)^2 * (4 * (V * r * S^2)) := by
        have := hfsq.trans (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4))
        gcongr
      _ = r * (64 * V * (α * S)^2) := by ring
      _ ≤ r * (D^2 * (α * S)^2) := by gcongr; nlinarith
      _ = r * (D * (α * S^2) / S)^2 := by field_simp
      _ ≤ _ := by gcongr
  · let W := ∑ x ∈ P, w x
    have hsf : |∑ x ∈ P, f x| ≤ 2 * θ * P.card := by
      calc
        _ ≤ ∑ x ∈ P, |f x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ P, (θ + (y x)^2 / θ) := by
          refine sum_le_sum fun x _ => (fac x).2.2.1.trans ?_
          have e : θ + (y x)^2 / θ - 2 * |y x| = (θ - |y x|)^2 / θ := by
            rw [sub_sq, sq_abs]; field_simp; ring
          have : 0 ≤ (θ - |y x|)^2 / θ := by positivity
          linarith
        _ = θ * P.card + Q / θ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]; ring
        _ ≤ _ := by
          have : Q / θ ≤ θ * P.card := by
            rw [div_le_iff₀ hθ]; exact (hsq.trans hsmall).trans (le_of_eq (by ring))
          linarith
    have hW : W = P.card - ∑ x ∈ P, f x := by
      dsimp only [W, w]; rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨s₁, s₂⟩ := abs_le.mp hsf
    have hW₁ : (1 - 2 * θ) * P.card ≤ W := by rw [hW]; linarith
    have hW₂ : W ≤ (1 + 2 * θ) * P.card := by rw [hW]; linarith
    have hW₀ : 0 < W := lt_of_lt_of_le (mul_pos (by linarith) hc₀) hW₁
    let q := (N : ℝ) / W
    have hq₀ : 0 ≤ q := by positivity
    have hq₁ : (1 - 3 * θ) * α' ≤ q := by
      rw [le_div_iff₀ hW₀]
      have h₁ : (1 - 3 * θ) * α' * W ≤ (1 - 3 * θ) * α' * ((1 + 2 * θ) * P.card) :=
        mul_le_mul_of_nonneg_left hW₂ (mul_nonneg (by linarith) hα'.le)
      have h₂ : (1 - 3 * θ) * (1 + 2 * θ) * (α' * P.card) ≤ (1 - θ) * (α' * P.card) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    have hq₂ : q ≤ 2 * α' := by
      rw [div_le_iff₀ hW₀]
      have h₁ : 2 * α' * ((1 - 2 * θ) * P.card) ≤ 2 * α' * W :=
        mul_le_mul_of_nonneg_left hW₁ (by positivity)
      have h₂ : 1 * (α' * P.card) ≤ 2 * (1 - 2 * θ) * (α' * P.card) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hqB : q * (3 * (A * S)) ≤ θ := by
      calc
        _ ≤ 2 * α' * (3 * (A * S)) := by gcongr
        _ = 6 * α' * (A * S) := by ring
        _ ≤ θ := hαS'
    have key := inclusion_sum P y w N hP hy (fun x _ => hδ₀.trans_le (hwpos x))
      (fun x _ => hwB x) hNP (by
        have e : (N : ℝ) * (3 * (A * S)) / ∑ x ∈ P, w x = q * (3 * (A * S)) := by
          dsimp only [q, W]; ring
        rw [e]; linarith)
    simp only [hww] at key
    change _ ≤ q * (∑ x ∈ P, y x * w x) + 3 * (q * (3 * (A * S))) * q * (Q + _) at key
    have hyw : ∑ x ∈ P, y x * w x = -∑ x ∈ P, y x * f x := by
      have e (x) : y x * w x = y x - y x * f x := by dsimp only [w]; ring
      simp only [e]; rw [sum_sub_distrib, hy, zero_sub]
    rw [hyw] at key
    have hG : 0 ≤ ∑ x ∈ P, y x * f x := sum_nonneg fun x _ => (fac x).2.2.2.2.1
    have k₁ := mul_le_mul_of_nonneg_right hq₁ hG
    have k₂ : 3 * (q * (3 * (A * S))) * q * (Q + ∑ x ∈ P, (f x)^2) ≤ 30 * θ * α' * Q := by
      calc
        _ ≤ 3 * θ * (2 * α') * (Q + 4 * Q) := by gcongr
        _ = _ := by ring
    change _ - 30 * θ * α' * Q ≤ _
    linarith

end WindowShort
