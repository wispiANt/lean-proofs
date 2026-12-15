module

public import FMS1.Cycbp.Basic
import all FMS1.Cycbp.Basic
public import Mathlib.NumberTheory.FrobeniusNumber

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Sylvester.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# Σ = {α(k−2) + βk} and Sylvester's formula (paper draft, sec_prelim.tex, Lemma "Sylvester")

`InSig k X` : the integer `X` lies in Σ = {α(k−2) + βk : α, β ∈ ℕ}.
(a) `F k ∉ Σ`; (b) every integer `X > F k` lies in Σ — both from Mathlib's Chicken McNugget theorem
`frobeniusNumber_pair` (Frobenius number of {m, n} is mn − m − n), with m = k − 2, n = k.

Status: 0 `sorry`, 0 `axiom`.
-/

namespace Cycbp

/-- `X ∈ Σ = {α(k−2) + βk : α, β ∈ ℕ}` (as an integer; negative integers are never in Σ). -/
def InSig (k : ℕ) (X : ℤ) : Prop := ∃ α β : ℕ, X = (α : ℤ) * ((k : ℤ) - 2) + (β : ℤ) * k

theorem InSig.zero (k : ℕ) : InSig k 0 := ⟨0, 0, by simp⟩

theorem InSig.add {k : ℕ} {X Y : ℤ} (hX : InSig k X) (hY : InSig k Y) : InSig k (X + Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem InSig.nonneg {k : ℕ} (hk : 2 ≤ k) {X : ℤ} (hX : InSig k X) : 0 ≤ X := by
  obtain ⟨a, b, rfl⟩ := hX
  have : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
  positivity

/-- A finite sum of elements of Σ lies in Σ. -/
theorem InSig.sum {k : ℕ} (g : ℕ → ℤ) : ∀ m, (∀ t, t < m → InSig k (g t)) →
    InSig k (∑ t ∈ Finset.range m, g t)
  | 0, _ => by simpa using InSig.zero k
  | m + 1, h => by
    rw [Finset.sum_range_succ]
    exact (InSig.sum g m (fun t ht => h t (by omega))).add (h m (by omega))

theorem coprime_sub_two {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : Nat.Coprime (k - 2) k := by
  have h2 : Nat.gcd (k - 2) k ∣ 2 := by
    have := Nat.dvd_sub (Nat.gcd_dvd_right (k - 2) k) (Nat.gcd_dvd_left (k - 2) k)
    rwa [show k - (k - 2) = 2 by omega] at this
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · exact h
  · exfalso
    have : 2 ∣ k := h ▸ Nat.gcd_dvd_right (k - 2) k
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)

theorem F_eq_frob {k : ℕ} (hk : 5 ≤ k) : (k - 2) * k - (k - 2) - k = F k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 2) * (j + 5) = j * j + 8 * j + 15 := by
    rw [show j + 5 - 2 = j + 3 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

theorem inSig_iff_closure {k : ℕ} (hk : 5 ≤ k) (X : ℕ) :
    InSig k X ↔ X ∈ AddSubmonoid.closure ({k - 2, k} : Set ℕ) := by
  rw [AddSubmonoid.mem_closure_pair]
  have hc : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    simp only [smul_eq_mul]
    have : ((a * (k - 2) + b * k : ℕ) : ℤ) = (X : ℤ) := by push_cast [hc]; linarith
    exact_mod_cast this
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    simp only [smul_eq_mul] at h
    rw [← h]
    push_cast [hc]
    ring

/-- **Sylvester (a).** `F ∉ Σ`. -/
theorem not_inSig_F {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : ¬ InSig k (F k) := by
  have h := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair (coprime_sub_two hk hodd) (by omega) (by omega))).1
  rw [F_eq_frob hk] at h
  rw [inSig_iff_closure hk]
  exact h

/-- **Sylvester (b).** Every integer `X > F` lies in Σ. -/
theorem inSig_of_gt {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) {X : ℤ} (hX : (F k : ℤ) < X) :
    InSig k X := by
  have h := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair (coprime_sub_two hk hodd) (by omega) (by omega))).2
  rw [F_eq_frob hk] at h
  obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, X = Y := ⟨X.toNat, by omega⟩
  rw [inSig_iff_closure hk]
  exact h Y (by exact_mod_cast hX)

end Cycbp
