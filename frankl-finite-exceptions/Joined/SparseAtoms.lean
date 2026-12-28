module

public import Mathlib.Data.Nat.Choose.Basic
public import Joined.SplitRatio

@[expose] public section

/-! Binary-split atoms and their central log ratios (§3.1).
The adjacent-atom recurrence is from earlier work on this problem. -/

open Finset

namespace Diffuse

/-- The hypergeometric atom `C(K,k) C(M-K,s-k) / C(M,s)` (zero for `k > s`). -/
noncomputable def splitAtom (M K s k : ℕ) : ℝ :=
  if k ≤ s then (K.choose k : ℝ) * ((M - K).choose (s - k) : ℝ) / (M.choose s : ℝ) else 0

lemma splitAtom_nonneg (M K s k : ℕ) : 0 ≤ splitAtom M K s k := by
  unfold splitAtom; split_ifs <;> positivity

lemma splitAtom_eq_zero {M K s k : ℕ} (h : s < k) : splitAtom M K s k = 0 := by
  unfold splitAtom; rw [ite_eq_right (by omega)]

lemma splitAtom_reflect {M K s k : ℕ} (hK : K ≤ M) (hk : k ≤ s) :
    splitAtom M (M - K) s (s - k) = splitAtom M K s k := by
  unfold splitAtom
  rw [ite_eq_left (Nat.sub_le _ _), ite_eq_left hk, Nat.sub_sub_self hK, Nat.sub_sub_self hk]
  ring

/-- The recurrence of the atoms, in real form. -/
lemma splitAtom_succ {M K : ℕ} (hK : K ≤ M) (s k : ℕ) :
    splitAtom M K s (k + 1) * (((k : ℝ) + 1) * (M - K - s + k + 1)) =
      splitAtom M K s k * (((K : ℝ) - k) * (s - k)) := by
  rcases lt_trichotomy k s with h | h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    unfold splitAtom
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show k + m + 1 - (k + 1) = m by omega,
      show k + m + 1 - k = m + 1 by omega]
    have h1 : (K.choose (k + 1) : ℝ) * (k + 1) = K.choose k * ((K : ℝ) - k) := by
      rcases le_or_gt k K with h | h
      · have := Nat.choose_succ_right_eq K k
        have h2 : ((K.choose (k + 1) * (k + 1) : ℕ) : ℝ) = (K.choose k * (K - k) : ℕ) := by rw [this]
        push_cast [Nat.cast_sub h] at h2; exact h2
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h2 : ((M - K).choose (m + 1) : ℝ) * (m + 1) = (M - K).choose m * ((M : ℝ) - K - m) := by
      rcases le_or_gt m (M - K) with h | h
      · have := Nat.choose_succ_right_eq (M - K) m
        have h2 : (((M - K).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
          ((M - K).choose m * (M - K - m) : ℕ) := by rw [this]
        push_cast [Nat.cast_sub h, Nat.cast_sub hK] at h2; exact h2
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    push_cast
    calc _ = ((K.choose (k + 1) : ℝ) * (k + 1)) * ((M - K).choose m * ((M : ℝ) - K - m)) /
          (M.choose (k + m + 1) : ℝ) := by ring
      _ = _ := by rw [h1, ← h2]; ring
  · subst h; rw [splitAtom_eq_zero (Nat.lt_succ_self _)]; simp
  · rw [splitAtom_eq_zero h, splitAtom_eq_zero (by omega)]; simp

noncomputable def splitMatchedVariance (l s h : ℝ) : ℝ :=
  h * (l - h) * s * (l - s) / l ^ 3

/-- In a sparse split, the local log ratio is uniform in the sampling rate,
with the squared-jump count as the scale. -/
theorem split_atom_log_ratio_error {l s h k : ℕ} (hh : 12 ≤ h) (hhl : 2 * h ≤ l)
    (hs : l ≤ 3 * s) (hsl : 2 * s ≤ l)
    (hx : |(k : ℝ) - (h : ℝ) * s / l| ≤ h / 12) :
    |Real.log (splitAtom l s h (k + 1)) - Real.log (splitAtom l s h k) +
      ((k : ℝ) - (h : ℝ) * s / l) / splitMatchedVariance l s h| ≤
        128 * (1 / h + ((k : ℝ) - (h : ℝ) * s / l) ^ 2 / (h : ℝ) ^ 2) := by
  let x := (k : ℝ) - (h : ℝ) * s / l
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h₁ : (12 : ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (h : ℝ) ≤ l / 2 := by
    have h := (show (2 : ℝ) * h ≤ l by exact_mod_cast hhl)
    linarith
  have h₃ : (l : ℝ) / 3 ≤ s := by
    have h := (show (l : ℝ) ≤ 3 * s by exact_mod_cast hs)
    linarith
  have h₄ : (s : ℝ) ≤ l / 2 := by
    have h := (show (2 : ℝ) * s ≤ l by exact_mod_cast hsl)
    linarith
  have hm : (h : ℝ) * s / l ≤ h / 2 := by
    apply (div_le_iff₀ hl).mpr
    nlinarith [mul_le_mul_of_nonneg_left h₄ (show (0 : ℝ) ≤ h by positivity)]
  have hk : (k : ℝ) ≤ 7 * h / 12 := by linarith [(abs_le.mp hx).2]
  have hk₁ : (k : ℝ) + 1 ≤ 2 * h / 3 := by linarith
  have hkh : k + 1 ≤ h := by exact_mod_cast (show (k : ℝ) + 1 ≤ h by linarith)
  have hks : k + 1 ≤ s := by exact_mod_cast (show (k : ℝ) + 1 ≤ s by linarith)
  have hpos (i : ℕ) (hih : i ≤ h) (his : i ≤ s) : 0 < splitAtom l s h i := by
    rw [splitAtom, ite_eq_left hih]
    have hlo : h - i ≤ l - s := by omega
    exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos his)
      (by exact_mod_cast Nat.choose_pos hlo)) (by exact_mod_cast Nat.choose_pos (by omega : h ≤ l))
  have hk₀ := hpos k (by omega) (by omega)
  have hk₁₀ := hpos (k + 1) hkh hks
  have hden : 0 < ((k : ℝ) + 1) * ((l : ℝ) - s - h + k + 1) := by
    apply mul_pos (by positivity)
    linarith [show (0 : ℝ) ≤ k by positivity]
  have hrec := splitAtom_succ (M := l) (K := s) (by omega) h k
  have heq : splitAtom l s h (k + 1) / splitAtom l s h k =
      (((s : ℝ) - k) * ((h : ℝ) - k)) / (((k : ℝ) + 1) * (l - s - h + k + 1)) := by
    exact (div_eq_div_iff hk₀.ne' hden.ne').mpr (by simpa only [mul_comm (splitAtom l s h k)] using hrec)
  rw [← Real.log_div hk₁₀.ne' hk₀.ne', heq]
  have hA : (h : ℝ) * (l - s) / l - x = h - k := by dsimp [x]; field_simp; ring
  have hB : (s : ℝ) * (l - h) / l - x = s - k := by dsimp [x]; field_simp; ring
  have hC : (h : ℝ) * s / l + x + 1 = k + 1 := by dsimp [x]; ring
  have hD : ((l : ℝ) - h) * (l - s) / l + x + 1 = l - s - h + k + 1 := by
    dsimp [x]; field_simp; ring
  have hbound := balanced_split_log_ratio_error h₁ h₂ h₃
    (show (s : ℝ) ≤ 2 * l / 3 by linarith) (show |x| ≤ h / 12 from hx)
  simp only at hbound
  rw [hA, hB, hC, hD, mul_comm ((h : ℝ) - k)] at hbound
  exact hbound

end Diffuse
