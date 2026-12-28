module

public import FixedProof.Corner.CalcAlg

@[expose] public section

/-! The three cancellations with a uniform constant. -/
open Asymptotics Filter
namespace Corner

theorem alg_all (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧ ∀ h w X Y T : ℝ, 0 < h → 4 * C * h ≤ 1 → 1 ≤ w → 1 ≤ w * h ^ 2 →
    |X| ≤ C * h → |X - Y| ≤ C / w → |T - (X + Y) / 2| ≤ C / w ^ 2 →
    |1 - X / 2 + X ^ 2 / 12 - Real.exp (-T) * (1 + Y / 2 + Y ^ 2 / 12)| ≤ K * (h ^ 4 + h / w) ∧
    |-(1 / 2) + X / 6 + Real.exp (-T) * (1 + Y / 2 + Y ^ 2 / 12) - Real.exp (-T) * (1 / 2 + Y / 6)|
      ≤ K * (h ^ 3 + 1 / w) ∧
    |1 / 6 - Real.exp (-T) * (1 + Y / 2 + Y ^ 2 / 12) + 2 * Real.exp (-T) * (1 / 2 + Y / 6) - Real.exp (-T) / 6|
      ≤ K * (h ^ 2 + 1 / w) := by
  let α := {a : ℝ × ℝ × ℝ × ℝ × ℝ // 0 < a.1 ∧ 4 * C * a.1 ≤ 1 ∧ 1 ≤ a.2.1 ∧ 1 ≤ a.2.1 * a.1 ^ 2 ∧
    |a.2.2.1| ≤ C * a.1 ∧ |a.2.2.1 - a.2.2.2.1| ≤ C / a.2.1 ∧ |a.2.2.2.2 - (a.2.2.1 + a.2.2.2.1) / 2| ≤ C / a.2.1 ^ 2}
  let h : α → ℝ := fun a => a.1.1
  let W : α → ℝ := fun a => 1 / a.1.2.1
  let X : α → ℝ := fun a => a.1.2.2.1
  let Y : α → ℝ := fun a => a.1.2.2.2.1
  let T : α → ℝ := fun a => a.1.2.2.2.2
  have hh : ∀ a, 0 < h a := fun a => a.2.1
  have hCh : ∀ a, 4 * C * h a ≤ 1 := fun a => a.2.2.1
  have hh1 : ∀ a, h a ≤ 1 := fun a => by nlinarith [hh a, hCh a]
  have hw1 : ∀ a : α, 1 ≤ a.1.2.1 := fun a => a.2.2.2.1
  have hW : ∀ a, 0 < W a := fun a => one_div_pos.2 (lt_of_lt_of_le one_pos (hw1 a))
  have hWh : ∀ a, W a ≤ h a ^ 2 := fun a => by
    have := a.2.2.2.2.1; have h1 := hw1 a
    show 1 / a.1.2.1 ≤ a.1.1 ^ 2
    rw [div_le_iff₀ (by linarith)]; linarith
  have hX : ∀ a, |X a| ≤ C * h a := fun a => a.2.2.2.2.2.1
  have hXY : ∀ a, |X a - Y a| ≤ C * W a := fun a => by
    have := a.2.2.2.2.2.2.1; rwa [div_eq_mul_one_div] at this
  have hT : ∀ a, |T a - (X a + Y a) / 2| ≤ C * W a ^ 2 := fun a => by
    have := a.2.2.2.2.2.2.2
    have e : C * W a ^ 2 = C / a.1.2.1 ^ 2 := by show C * (1 / a.1.2.1) ^ 2 = _; rw [one_div_pow]; ring
    rw [e]; exact this
  have hC0 : 0 < C := by linarith
  have hCW : ∀ a, C * W a ≤ h a := fun a => by
    have h1 := mul_le_mul_of_nonneg_left (hWh a) hC0.le
    have h2 := mul_le_mul_of_nonneg_right (hCh a) (hh a).le
    have := mul_pos hC0 (pow_pos (hh a) 2)
    nlinarith
  have hW1 : ∀ a, W a ≤ 1 := fun a => (hWh a).trans (pow_le_one₀ (hh a).le (hh1 a))
  have hh4 : ∀ a, h a ≤ 1 / 4 := fun a => by nlinarith [hh a, hCh a]
  let s : α → ℝ := fun a => (X a + Y a) / 2
  let e : α → ℝ := fun a => X a - Y a
  let u : α → ℝ := fun a => T a - (X a + Y a) / 2
  let r : α → ℝ := fun a => Real.exp (-T a) - (1 - T a + T a ^ 2 / 2 - T a ^ 3 / 6)
  have hs0 : ∀ a, |s a| ≤ 2 * C * h a := fun a => by
    have e1 : s a = X a - (X a - Y a) / 2 := by simp only [s]; ring
    have h1 := abs_sub (X a) ((X a - Y a) / 2)
    rw [abs_div, abs_two] at h1
    rw [e1]; nlinarith [hX a, hXY a, hCW a, hh a]
  have hT0 : ∀ a, |T a| ≤ 3 * C * h a := fun a => by
    have e1 : T a = s a + u a := by simp only [s, u]; ring
    have h1 := abs_add_le (s a) (u a)
    have h2 : |u a| ≤ C * h a := (hT a).trans (by
      have : W a ^ 2 ≤ W a := by nlinarith [hW a, hW1 a]
      nlinarith [hCW a, hh a])
    rw [e1]; nlinarith [hs0 a]
  have hs : s =O[⊤] fun a => h a ^ 1 * W a ^ 0 := IsBigO.of_bound (2 * C) (Eventually.of_forall fun a => by
    simpa [abs_of_pos (hh a)] using hs0 a)
  have he : e =O[⊤] fun a => h a ^ 0 * W a ^ 1 := IsBigO.of_bound C (Eventually.of_forall fun a => by
    simpa [abs_of_pos (hW a)] using hXY a)
  have hu : u =O[⊤] fun a => h a ^ 0 * W a ^ 2 := IsBigO.of_bound C (Eventually.of_forall fun a => by
    simpa [abs_of_pos (hW a)] using hT a)
  have hr : r =O[⊤] fun a => h a ^ 4 * W a ^ 0 := IsBigO.of_bound (81 * C ^ 4) (Eventually.of_forall fun a => by
    have h1 : |(-T a)| ≤ 1 := by rw [abs_neg]; nlinarith [hT0 a, hCh a, hh a]
    have h2 := Real.exp_bound h1 (n := 4) (by norm_num)
    have e1 : r a = Real.exp (-T a) - ∑ m ∈ Finset.range 4, (-T a) ^ m / m.factorial := by
      simp only [r, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
    rw [← e1, abs_neg] at h2
    have h3 : |T a| ^ 4 ≤ (3 * C * h a) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hT0 a) 4
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by have := hh a; positivity)]
    have h4 : (0:ℝ) ≤ |T a| ^ 4 := by positivity
    have : ((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℕ) * (4 : ℕ)) ≤ 1 := by norm_num [Nat.factorial]
    calc |r a| ≤ _ := h2
      _ ≤ |T a| ^ 4 * 1 := mul_le_mul_of_nonneg_left this h4
      _ ≤ (3 * C * h a) ^ 4 * 1 := by gcongr
      _ = _ := by ring)
  obtain ⟨K0, hK0, h0⟩ := (algA0 hh hh1 hW hWh hs he hu hr).exists_pos
  obtain ⟨K1, hK1, h1⟩ := (algA1 hh hh1 hW hWh hs he hu hr).exists_pos
  obtain ⟨K2, hK2, h2⟩ := (algA2 hh hh1 hW hWh hs he hu hr).exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_top] at h0 h1 h2
  refine ⟨K0 + K1 + K2, by positivity, fun h' w' X' Y' T' a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  let a : α := ⟨(h', w', X', Y', T'), a1, a2, a3, a4, a5, a6, a7⟩
  have eX : s a + e a / 2 = X' := by show (X' + Y') / 2 + (X' - Y') / 2 = X'; ring
  have eY : s a - e a / 2 = Y' := by show (X' + Y') / 2 - (X' - Y') / 2 = Y'; ring
  have eT : s a + u a = T' := by show (X' + Y') / 2 + (T' - (X' + Y') / 2) = T'; ring
  have eR : 1 - T' + T' ^ 2 / 2 - T' ^ 3 / 6 + r a = Real.exp (-T') := by
    show 1 - T' + T' ^ 2 / 2 - T' ^ 3 / 6 + (Real.exp (-T') - (1 - T' + T' ^ 2 / 2 - T' ^ 3 / 6)) = _; ring
  have hh' : h a = h' := rfl
  have hW' : W a = 1 / w' := rfl
  have b0 := h0 a; have b1 := h1 a; have b2 := h2 a
  have w0 : 0 < w' := by linarith
  simp only [eX, eY, eT, eR, hh', hW', Real.norm_eq_abs, pow_zero, pow_one, mul_one, one_mul] at b0 b1 b2
  have q0 : 0 ≤ h' ^ 4 + h' * (1 / w') := by positivity
  have q1 : 0 ≤ h' ^ 3 + 1 / w' := by positivity
  have q2 : 0 ≤ h' ^ 2 + 1 / w' := by positivity
  rw [abs_of_nonneg q0] at b0; rw [abs_of_nonneg q1] at b1; rw [abs_of_nonneg q2] at b2
  refine ⟨?_, ?_, ?_⟩
  · refine b0.trans ?_
    rw [div_eq_mul_one_div h' w']; gcongr; linarith
  · refine b1.trans ?_; gcongr; linarith
  · refine b2.trans ?_; gcongr; linarith

end Corner
