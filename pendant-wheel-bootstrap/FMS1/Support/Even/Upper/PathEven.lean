module

public import FMS1.Cycbp.PathRound
import all FMS1.Cycbp.PathRound

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/PathEven.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.path`: the process on a path, even `k` (converse of `signed_diff`)

For even `k ≥ 4`, `n ≥ 2(k−1)`, `i ≥ 1` and `x < y` in `Fin n`: if `(k−1)^i − (y−x) ∈ Σ`, then `xy` is an edge
of `P_n^i`. (Σ has only even elements, so `y − x` is then odd.)

The proof adapts `PP_of_inSig` (odd `k`): the round-2 witnesses are re-proved for `4 ≤ k`, and
the "small difference" lemma is replaced by one for odd differences.
-/

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem path_up_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by
  have hy := y.isLt
  have hS : (s - 1) * (k - 1) + (k - 1) = s * (k - 1) := by
    rw [← Nat.succ_mul]; congr 1; omega
  let g : ℕ → ℕ := fun t =>
    if t ≤ p then x.val + t
    else if t ≤ p + 1 + q then x.val + 2 * p + (k - 1) + 1 - t
    else x.val + p + (k - 1) - q + (t - p - 1 - q) * (k - 1)
  have g1 : ∀ t, t ≤ p → g t = x.val + t := fun t h => by simp [g, h]
  have g2 : ∀ t, p < t → t ≤ p + 1 + q → g t = x.val + 2 * p + (k - 1) + 1 - t := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, p + 1 + q < t → g t = x.val + p + (k - 1) - q + (t - p - 1 - q) * (k - 1) :=
    fun t h => by simp only [g]; split_ifs <;> omega
  have m1 : ∀ t, p + 1 + q < t → k - 1 ≤ (t - p - 1 - q) * (k - 1) := fun t h =>
    Nat.le_mul_of_pos_left _ (by omega)
  have m2 : ∀ t, t < k → (t - p - 1 - q) * (k - 1) ≤ (s - 1) * (k - 1) := fun t h =>
    Nat.mul_le_mul_right _ (by omega)
  have m3 : ∀ t₁ t₂, (t₁ - p - 1 - q) * (k - 1) = (t₂ - p - 1 - q) * (k - 1) →
      t₁ - p - 1 - q = t₂ - p - 1 - q := fun t₁ t₂ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  have m4 : ∀ t, p + 1 + q ≤ t →
      (t + 1 - p - 1 - q) * (k - 1) = (t - p - 1 - q) * (k - 1) + (k - 1) := fun t h => by
    rw [show t + 1 - p - 1 - q = (t - p - 1 - q) + 1 by omega, Nat.succ_mul]
  have m0 : (p + 1 + q - p - 1 - q) * (k - 1) = 0 := by
    rw [show p + 1 + q - p - 1 - q = 0 by omega, Nat.zero_mul]
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 (by omega)) ?_
  · intro t ht
    rcases (by omega : t ≤ p ∨ (p < t ∧ t ≤ p + 1 + q) ∨ p + 1 + q < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; have := m2 t ht; omega
  · intro t ht
    rcases (by omega : t + 1 ≤ p ∨ t = p ∨ (p < t ∧ t + 1 ≤ p + 1 + q) ∨ t = p + 1 + q ∨
        p + 1 + q < t) with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]
      have := m4 t (by omega); rw [h] at this ⊢; rw [m0] at this; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; have := m4 t (by omega); omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ ≤ p ∨ (p < t₁ ∧ t₁ ≤ p + 1 + q) ∨ p + 1 + q < t₁) with a | a | a <;>
    rcases (by omega : t₂ ≤ p ∨ (p < t₂ ∧ t₂ ≤ p + 1 + q) ∨ p + 1 + q < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; have := m1 t₂ c; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; have := m1 t₂ c; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; have := m1 t₁ a; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; have := m1 t₁ a; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; have := m3 t₁ t₂ (by omega); omega
  · rcases (by omega : s = 1 ∨ 2 ≤ s) with h | h
    · subst h; rw [g2 (k - 1) (by omega) (by omega)]; omega
    · rw [g3 (k - 1) (by omega), show k - 1 - p - 1 - q = s - 1 by omega]; omega

theorem path_S0_I_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : q ≤ x.val + 1) (hr : x.val + (k - 1) + 1 < n) : HasKPath (PP k n 1) k x y := by
  let g : ℕ → ℕ := fun t =>
    if t < q then x.val - t else if t ≤ 2 * q then x.val + (k - 1) + 1 + t - 2 * q
    else x.val + t - 2 * q
  have g1 : ∀ t, t < q → g t = x.val - t := fun t h => by simp [g, h]
  have g2 : ∀ t, q ≤ t → t ≤ 2 * q → g t = x.val + (k - 1) + 1 + t - 2 * q := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, 2 * q < t → g t = x.val + t - 2 * q := fun t h => by
    simp only [g]; split_ifs <;> omega
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 hq) ?_
  · intro t ht
    rcases (by omega : t < q ∨ (q ≤ t ∧ t ≤ 2 * q) ∨ 2 * q < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; omega
  · intro t ht
    rcases (by omega : t + 1 < q ∨ t + 1 = q ∨ (q ≤ t ∧ t + 1 ≤ 2 * q) ∨ t = 2 * q ∨ 2 * q < t)
      with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ < q ∨ (q ≤ t₁ ∧ t₁ ≤ 2 * q) ∨ 2 * q < t₁) with a | a | a <;>
    rcases (by omega : t₂ < q ∨ (q ≤ t₂ ∧ t₂ ≤ 2 * q) ∨ 2 * q < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; omega
  · rw [g3 (k - 1) (by omega)]; omega

theorem path_S0_II_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : x.val + 1 < q) (hr : (k - 1) + p ≤ n) : HasKPath (PP k n 1) k x y := by
  let g : ℕ → ℕ := fun t =>
    if t ≤ x.val then x.val - t else if t ≤ x.val + p then (k - 1) + t - x.val - 1
    else 2 * p + x.val - t
  have g1 : ∀ t, t ≤ x.val → g t = x.val - t := fun t h => by simp [g, h]
  have g2 : ∀ t, x.val < t → t ≤ x.val + p → g t = (k - 1) + t - x.val - 1 := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, x.val + p < t → g t = 2 * p + x.val - t := fun t h => by
    simp only [g]; split_ifs <;> omega
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 (by omega)) ?_
  · intro t ht
    rcases (by omega : t ≤ x.val ∨ (x.val < t ∧ t ≤ x.val + p) ∨ x.val + p < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; omega
  · intro t ht
    rcases (by omega : t + 1 ≤ x.val ∨ t = x.val ∨ (x.val < t ∧ t + 1 ≤ x.val + p) ∨
        t = x.val + p ∨ x.val + p < t) with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ ≤ x.val ∨ (x.val < t₁ ∧ t₁ ≤ x.val + p) ∨ x.val + p < t₁) with a | a | a <;>
    rcases (by omega : t₂ ≤ x.val ∨ (x.val < t₂ ∧ t₂ ≤ x.val + p) ∨ x.val + p < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; omega
  · rw [g3 (k - 1) (by omega)]; omega

/-- Round 2 for `4 ≤ k` (no parity assumption): differences in `S_2` are edges of `P_n^2`. -/
theorem PP2_of_S2_e {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by
  obtain ⟨s, p, q, hpq, he, he1⟩ := h
  have hy := y.isLt
  have hne : x ≠ y := fun e => by rw [e] at hxy; omega
  have hrx : (Fin.rev x).val = n - 1 - x.val := by simp [Fin.val_rev]; omega
  have hry : (Fin.rev y).val = n - 1 - y.val := by simp [Fin.val_rev]; omega
  have hner : Fin.rev y ≠ Fin.rev x := fun e => hne (Fin.rev_inj.mp e).symm
  rcases (by omega : 2 ≤ s ∨ s = 1 ∨ s = 0) with hs | rfl | rfl
  · have h2 : 2 * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ hs
    exact PP2_of_kpath hne (path_up_e hk (s := s) (p := p) (q := q) (by omega) hpq (by omega)
      (by omega))
  · rw [one_mul] at he
    by_cases hr : x.val + p + (k - 1) < n
    · exact PP2_of_kpath hne (path_up_e hk (s := 1) (p := p) (q := q) le_rfl hpq (by omega) hr)
    · apply PP_adj_of_rev
      exact PP2_of_kpath hner (path_up_e hk (s := 1) (p := p) (q := q) le_rfl hpq
        (by rw [hrx, hry]; omega) (by rw [hry]; omega))
  · rw [zero_mul] at he
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · apply proc_mono k _ (by omega : 1 ≤ 2)
      exact (PP1_adj (by omega)).mpr (by omega)
    by_cases hp1 : p = q + 1
    · apply proc_mono k _ (by omega : 1 ≤ 2)
      exact (PP1_adj (by omega)).mpr (by omega)
    have hpq2 : q + 1 < p := by omega
    have core : ∀ x' y' : Fin n, x'.val < y'.val → y'.val + q = x'.val + p →
        x'.val ≤ n - 1 - y'.val → (PP k n 2).Adj x' y' := by
      intro x' y' hxy' he' hlm
      have hne' : x' ≠ y' := fun e => by rw [e] at hxy'; omega
      have hy' := y'.isLt
      by_cases hl : q ≤ x'.val + 1
      · exact PP2_of_kpath hne' (path_S0_I_e hk hq (by omega) he' hpq2 hl (by omega))
      · exact PP2_of_kpath hne' (path_S0_II_e hk hq (by omega) he' hpq2 (by omega) (by omega))
    by_cases hlm : x.val ≤ n - 1 - y.val
    · exact core x y hxy (by omega) hlm
    · apply PP_adj_of_rev
      exact core (Fin.rev y) (Fin.rev x) (by rw [hrx, hry]; omega) (by rw [hrx, hry]; omega)
        (by rw [hrx, hry]; omega)

/-- For even `k ≥ 4`, every odd `e` with `1 ≤ e ≤ 2b + 1` lies in `S_2`. -/
theorem S2_of_odd {k e : ℕ} (hk : 4 ≤ k) (heven : Even k) (hodd : e % 2 = 1)
    (h2 : e ≤ 2 * (k - 1) + 1) : S2 k e := by
  obtain ⟨r, hr⟩ := heven
  by_cases hb : e ≤ k - 1
  · exact ⟨0, (k - 1 + e) / 2, (k - 1 - e) / 2, by omega, by omega, by omega⟩
  · by_cases hb2 : e < 2 * (k - 1)
    · exact ⟨1, (e - 1) / 2, (2 * (k - 1) - 1 - e) / 2, by omega, by omega, by omega⟩
    · refine ⟨2, (e - (k - 1) - 2) / 2, (3 * (k - 1) - 2 - e) / 2, by omega, by omega, by omega⟩

theorem S2_of_group_e {k e a c : ℕ} (hk : 4 ≤ k) (hac : a + c ≤ k - 2)
    (he : e + a * (k - 2) + c * k = (k - 1) ^ 2) : S2 k e := by
  refine ⟨k - 1 - a - c, a, c, by omega, ?_, ?_⟩
  · have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
    have hs : ((k - 1 - a - c : ℕ) : ℤ) = (k : ℤ) - 1 - a - c := by
      omega
    have he' : (e : ℤ) + a * ((k : ℤ) - 2) + c * k = ((k : ℤ) - 1) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) he
      push_cast [hk2, hk1] at this
      linarith
    zify [show a + c ≤ k - 1 by omega, show a ≤ k - 1 by omega, show 1 ≤ k by omega] at hs ⊢
    rw [hs]
    linear_combination he'
  · by_contra h0
    have h0' : e = 0 := by omega
    subst h0'
    have h3 : a * (k - 2) + c * k ≤ (k - 2) * k := by
      calc a * (k - 2) + c * k ≤ a * k + c * k := by
            have := Nat.mul_le_mul_left a (show k - 2 ≤ k by omega); omega
        _ = (a + c) * k := by ring
        _ ≤ (k - 2) * k := Nat.mul_le_mul_right _ hac
    have h4 : (k - 2) * k < (k - 1) ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
      nlinarith
    omega

theorem group_lt_e {k a c : ℕ} (hk : 4 ≤ k) (hac : a + c ≤ k - 2) :
    a * (k - 2) + c * k < (k - 1) ^ 2 := by
  have h3 : a * (k - 2) + c * k ≤ (k - 2) * k := by
    calc a * (k - 2) + c * k ≤ a * k + c * k := by
          have := Nat.mul_le_mul_left a (show k - 2 ≤ k by omega); omega
      _ = (a + c) * k := by ring
      _ ≤ (k - 2) * k := Nat.mul_le_mul_right _ hac
  have h4 : (k - 2) * k < (k - 1) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    nlinarith
  omega

theorem block_sum_e {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n) (e : ℕ → ℕ), (∀ j, j < (k - 1) ^ (i - 2) → S2 k (e j)) →
      x.val + ∑ j ∈ Finset.range ((k - 1) ^ (i - 2)), e j = y.val → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y e he hsum
    simp only [Nat.sub_self, pow_zero, Finset.sum_range_one] at he hsum
    obtain ⟨s, p, q, -, -, h1⟩ := he 0 one_pos
    have hxy : x.val < y.val := by omega
    exact PP2_of_S2_e hk hn hxy (by rw [show y.val - x.val = e 0 by omega]; exact he 0 one_pos)
  | succ i hi ih =>
    intro x y e he hsum
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at he hsum
    have he1 : ∀ j, j < (k - 1) * T → 1 ≤ e j := fun j hj => by
      obtain ⟨_, _, _, -, -, h⟩ := he j hj; exact h
    let g : ℕ → ℕ := fun t => x.val + ∑ m ∈ Finset.range (t * T), e m
    have gsucc : ∀ t, g (t + 1) = g t + ∑ r ∈ Finset.range T, e (t * T + r) := fun t => by
      simp only [g]
      rw [show (t + 1) * T = t * T + T by ring, Finset.sum_range_add]
      ring
    have block_pos : ∀ t, t < k - 1 → 1 ≤ ∑ r ∈ Finset.range T, e (t * T + r) := fun t ht => by
      have h0 : e (t * T + 0) ≤ ∑ r ∈ Finset.range T, e (t * T + r) :=
        Finset.single_le_sum (f := fun r => e (t * T + r)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hT1)
      have : t * T + 0 < (k - 1) * T := by
        have := Nat.mul_le_mul_right T (show t + 1 ≤ k - 1 by omega); rw [Nat.succ_mul] at this
        omega
      have := he1 _ this
      omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ k - 1 → g t₁ < g t₂ := by
      intro t₁ t₂ h12 h2
      induction t₂, h12 using Nat.le_induction with
      | base => rw [gsucc]; have := block_pos t₁ (by omega); omega
      | succ t₂ h ih' => rw [gsucc]; have := ih' (by omega); omega
    have gend : g (k - 1) = y.val := hsum
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h le_rfl; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxy : x ≠ y := fun e' => by
      have := gmono 0 (k - 1) (by omega) le_rfl
      simp only [g, zero_mul, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at this
      rw [hsum, e'] at this; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxy, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (fun r => e (t * T + r)) ?_ ?_
      · intro r hr
        apply he
        have := Nat.mul_le_mul_right T (show t + 1 ≤ k - 1 by omega); rw [Nat.succ_mul] at this
        omega
      · show g t + _ = g (t + 1)
        rw [gsucc]
    · intro t₁ t₂ h₁ h₂ e'
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h (by omega); omega
      · exact h
      · have := gmono t₂ t₁ h (by omega); omega

theorem b_odd {k : ℕ} (hk : 4 ≤ k) (heven : Even k) (j : ℕ) : (k - 1) ^ j % 2 = 1 := by
  have h : Odd (k - 1) := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r - 1, by omega⟩
  exact Nat.odd_iff.mp (h.pow)

/-- Odd differences `1 ≤ y − x ≤ (2b+1)·b^{i−2}` are edges of `P_n^i` (even `k`, `i ≥ 2`). -/
theorem block_small_e {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val → (y.val - x.val) % 2 = 1 →
      y.val - x.val ≤ (2 * (k - 1) + 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y hxy hodd hd
    simp only [Nat.sub_self, pow_zero, mul_one] at hd
    exact PP2_of_S2_e hk hn hxy (S2_of_odd hk heven hodd hd)
  | succ i hi ih =>
    intro x y hxy hodd hd
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hTodd : T % 2 = 1 := b_odd hk heven _
    have hbodd : (k - 1) % 2 = 1 := by have := b_odd hk heven 1; rwa [pow_one] at this
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at hd
    by_cases hsmall : y.val - x.val ≤ (2 * (k - 1) + 1) * T
    · exact proc_mono k _ (by omega) (ih x y hxy hodd hsmall)
    obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = (2 * (k - 1) + 1) * T := ⟨_, rfl⟩
    have hWodd : W % 2 = 1 := by
      rw [hW, Nat.mul_mod, hTodd]; omega
    have hWT : T ≤ W := by rw [hW]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hW3 : 2 * (k - 1) + 1 ≤ W := by rw [hW]; exact Nat.le_mul_of_pos_right _ hT1
    set M := (W - 1) / 2 with hM
    have hM2 : 2 * M + 1 = W := by omega
    have hd' : d ≤ (k - 1) * W := by
      rw [hW]; have : (2 * (k - 1) + 1) * ((k - 1) * T) = (k - 1) * ((2 * (k - 1) + 1) * T) := by
        ring
      omega
    have hbW : (k - 1) * W = 2 * ((k - 1) * M) + (k - 1) := by rw [← hM2]; ring
    have hdb : k - 1 ≤ d := by omega
    obtain ⟨m, hm⟩ : ∃ m, m = (d - (k - 1)) / 2 := ⟨_, rfl⟩
    have hm2 : 2 * m + (k - 1) = d := by omega
    have hmle : m + 0 ≤ (k - 1) * M := by omega
    obtain ⟨a, c, hac, hsa, -⟩ := distribute M (k - 1) m 0 hmle
    let g : ℕ → ℕ := fun t => x.val + t + 2 * ∑ s ∈ Finset.range t, a s
    have gsucc : ∀ t, g (t + 1) = g t + 1 + 2 * a t := fun t => by
      simp only [g]; rw [Finset.sum_range_succ]; ring
    have gstep : ∀ t, g t < g (t + 1) := fun t => by rw [gsucc]; omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → g t₁ < g t₂ := by
      intro t₁ t₂ h12
      induction t₂, h12 using Nat.le_induction with
      | base => exact gstep t₁
      | succ t₂ h ihm => exact lt_trans ihm (gstep t₂)
    have gend : g (k - 1) = y.val := by
      simp only [g]; rw [hsa]; omega
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxyne : x ≠ y := fun e => by rw [e] at hxy; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxyne, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      have hat := hac t (by omega)
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (gmono t (t + 1) (by omega)) ?_ ?_
      · show (g (t + 1) - g t) % 2 = 1
        rw [gsucc]; omega
      · show g (t + 1) - g t ≤ (2 * (k - 1) + 1) * T
        rw [gsucc, ← hW]; omega
    · intro t₁ t₂ h₁ h₂ e
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h; omega
      · exact h
      · have := gmono t₂ t₁ h; omega

/-- The even analogue of `PP_of_inSig`, for `i ≥ 2`. -/
theorem PP_of_inSig_e {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by
  set T := (k - 1) ^ (i - 2) with hT
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbi : (k - 1) ^ i = (k - 1) ^ 2 * T := by rw [hT, ← pow_add]; congr 1; omega
  obtain ⟨α, β, hαβ⟩ := hX
  obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
  have hX : (k - 1) ^ i = d + (α * (k - 2) + β * k) := by
    have : (((k - 1) ^ i : ℕ) : ℤ) = ((d + (α * (k - 2) + β * k) : ℕ) : ℤ) := by
      push_cast [hk1, hk2, hdd, show x.val ≤ y.val by omega]
      linarith
    exact_mod_cast this
  have hXeven : (α * (k - 2) + β * k) % 2 = 0 := by
    have h2 : Even (k - 2) := by obtain ⟨r, hr⟩ := heven; exact ⟨r - 1, by omega⟩
    exact Nat.even_iff.mp ((h2.mul_left α).add (heven.mul_left β))
  have hpodd := b_odd hk heven i
  have hdodd : d % 2 = 1 := by omega
  by_cases hsmall : y.val - x.val ≤ (2 * (k - 1) + 1) * T
  · exact block_small_e hk heven hn i hi x y hxy (by omega) hsmall
  have h3 : 2 * (k - 1) * T < d := by
    have : 2 * (k - 1) * T ≤ (2 * (k - 1) + 1) * T := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcount : α + β ≤ T * (k - 2) := by
    by_contra hc
    push Not at hc
    rw [hbi] at hX
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    simp only [show j + 4 - 2 = j + 2 by omega, show j + 4 - 1 = j + 3 by omega] at hX hc h3
    have h1 : T * (j + 2) * (j + 2) < (α + β) * (j + 2) :=
      Nat.mul_lt_mul_of_pos_right hc (by omega)
    have h2 : (α + β) * (j + 2) ≤ α * (j + 2) + β * (j + 4) := by nlinarith
    nlinarith
  obtain ⟨a, c, hac, hsa, hsc⟩ := distribute (k - 2) T α β hcount
  have hgl := fun j (hj : j < T) => group_lt_e hk (a := a j) (c := c j) (hac j hj)
  refine block_sum_e hk hn i hi x y (fun j => (k - 1) ^ 2 - (a j * (k - 2) + c j * k))
    (fun j hj => S2_of_group_e hk (hac j hj) (by have := hgl j hj; omega)) ?_
  have hsum : ∑ j ∈ Finset.range T, ((k - 1) ^ 2 - (a j * (k - 2) + c j * k)) +
      (α * (k - 2) + β * k) = T * (k - 1) ^ 2 := by
    rw [← hsa, ← hsc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j hj => by
        have := hgl j (Finset.mem_range.mp hj)
        show (k - 1) ^ 2 - (a j * (k - 2) + c j * k) + (a j * (k - 2) + c j * k) = (k - 1) ^ 2
        omega), Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hbi, mul_comm] at hX
  rw [← hT]
  omega

end EvPath

theorem PP_adj_of_inSig_even {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 1 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h2
  · obtain ⟨α, β, h⟩ := hX
    rw [pow_one] at h
    have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hd : (1 : ℤ) ≤ (y.val : ℤ) - x.val := by
      have : x.val + 1 ≤ y.val := hxy
      have : ((x.val + 1 : ℕ) : ℤ) ≤ (y.val : ℤ) := by exact_mod_cast this
      push_cast at this; linarith
    have hα0 : (0 : ℤ) ≤ α := by positivity
    have hβ : β = 0 := by
      by_contra hb
      have : (1 : ℤ) ≤ β := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
      nlinarith
    subst hβ
    rcases (by omega : α = 0 ∨ α = 1 ∨ 2 ≤ α) with rfl | rfl | h2
    · simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact (PP1_adj (by omega)).mpr (by omega)
    · simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at h
      exact (PP1_adj (by omega)).mpr (by omega)
    · have : (2 : ℤ) ≤ α := by exact_mod_cast h2
      nlinarith
  · exact EvPath.PP_of_inSig_e hk heven hn h2 hxy hX

end Cycbp
