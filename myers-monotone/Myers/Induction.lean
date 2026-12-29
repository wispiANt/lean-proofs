module

public import Myers.Two

@[expose] public section

namespace Myers
open Finset

def AtLine (k h : ℕ) : Prop :=
  ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), k*(h+k) ≤ n →
    n * R k h ≤ mono π k univ + k^2 * w (k+2) h

theorem lower_at_contact {k : ℕ} (hk : 0 < k) (hl : ∀ h, AtLine k h) : Lower k := by
  intro n π
  by_cases hn : n < k^2
  · simp [F_zero hn]
  have hq : k ≤ n/k := (Nat.le_div_iff_mul_le hk).2 (by rwa [← sq, ← not_lt])
  have h := hl (n/k-k) π (by rw [Nat.sub_add_cancel hq]; exact Nat.mul_div_le n k)
  simp only [R, w_choose, ← add_assoc, Nat.sub_add_cancel hq, mono_eq π k hk] at h
  rw [F_contact k n hk] at h
  exact Nat.le_of_add_le_add_right h

def Scalar (f : ℚ → ℚ → ℚ → ℚ) : Prop :=
  ∀ a b : ℕ, ∃ t : ℚ, 0 ≤ t ∧ t ≤ b ∧ t ≤ a ∧ 0 ≤ f t a b

theorem even_line {s h : ℕ} (hs : 0 < s) (ind : Lower s)
    (H : Scalar (Fe s h)) : AtLine (2*s) h := by
  intro n π _
  apply reduction_even π s h (ind.lines hs π)
  intro a b c d
  obtain ⟨t, h0, hb, ha, hf⟩ := H a b
  exact dual_even s h h0 hb ha hf c d

theorem odd_line {s h : ℕ} (hs : 0 < s) (ind : Lower s) (ind' : Lower (s+1))
    (H : Scalar (Fo s h)) : AtLine (2*s+1) h := by
  intro n π _
  apply reduction_odd π s h (ind.lines hs π) (ind'.lines (by omega) π)
  intro a b c d
  obtain ⟨t, h0, hb, ha, hf⟩ := H a b
  exact dual_odd s h h0 hb ha hf c d

theorem assemble
    (three : Lower 3)
    (four : ∀ h, 2 ≤ h ∧ h ≤ 4 → AtLine 4 h)
    (five : ∀ h, 1 ≤ h ∧ h ≤ 12 → AtLine 5 h)
    (even : ∀ s h, 2 ≤ s → ¬(s = 2 ∧ 2 ≤ h ∧ h ≤ 4) → Scalar (Fe s h))
    (odd : ∀ s h, 2 ≤ s → ¬(s = 2 ∧ 1 ≤ h ∧ h ≤ 12) → Scalar (Fo s h)) :
    Statement := by
  suffices all : ∀ k, 0 < k → Lower k from
    statement_of_lower fun k _ hk π => all k hk π
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hsmall : k ≤ 3
    · interval_cases k
      · exact fun π => (lower_one _ π).ge
      · exact lower_two
      · exact three
    obtain ⟨s, hs, he⟩ : ∃ s, 2 ≤ s ∧ (k = 2*s ∨ k = 2*s+1) :=
      ⟨k/2, by omega, by omega⟩
    apply lower_at_contact hk
    intro h
    rcases he with rfl|rfl
    · by_cases hex : s = 2 ∧ 2 ≤ h ∧ h ≤ 4
      · obtain ⟨rfl, hh⟩ := hex; exact four h hh
      exact even_line (by omega) (ih s (by omega) (by omega)) (even s h hs hex)
    · by_cases hex : s = 2 ∧ 1 ≤ h ∧ h ≤ 12
      · obtain ⟨rfl, hh⟩ := hex; exact five h hh
      exact odd_line (by omega) (ih s (by omega) (by omega))
        (ih (s+1) (by omega) (by omega)) (odd s h hs hex)
end Myers
