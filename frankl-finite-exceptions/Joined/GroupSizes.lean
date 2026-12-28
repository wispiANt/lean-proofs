module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs

/-- §31.1. Divide the rows into q-blocks and distribute the remainder
as pairs of extra rows, with at most one single extra row. -/
theorem artificial_group_sizes (r q : ℕ) (hq : 2 ≤ q) (he : q % 2 = 0)
    (hr : q ≤ r / q) :
    ∃ a b c : ℕ, c = r % 2 ∧
      a + b + c = r / q ∧ r = a*q + b*(q+2) + c*(q+1) := by
  let n := r / q
  let s := r % q
  let b := s / 2
  let c := s % 2
  let a := n - (b + c)
  have hdiv : s + q * n = r := Nat.mod_add_div r q
  have hrest : s < q := Nat.mod_lt _ (by omega)
  have htwo : c + 2 * b = s := Nat.mod_add_div s 2
  have hcount : b + c ≤ n := by omega
  have hs : s % 2 = r % 2 := by
    rw [← hdiv, Nat.add_mod, Nat.mul_mod, he, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  refine ⟨a,b,c,hs,?_,?_⟩
  · dsimp [a]; omega
  · have hn : a + b + c = n := by dsimp [a]; omega
    calc
      r = s + q*n := hdiv.symm
      _ = a*q + b*(q+2) + c*(q+1) := by rw [← hn, ← htwo]; ring

/-- When the children are formed by nearly halving the group count,
their row counts have the factor-four bound used in §31.2. -/
theorem artificial_child_ratio (q n₁ n₂ b₁ b₂ : ℕ) (hq : 2 ≤ q)
    (hn₁ : n₁ ≤ 2*n₂) (hn₂ : n₂ ≤ 2*n₁)
    (hl₁ : q*n₁ ≤ b₁) (hl₂ : q*n₂ ≤ b₂)
    (hu₁ : b₁ ≤ (q+2)*n₁) (hu₂ : b₂ ≤ (q+2)*n₂) :
    b₁ + b₂ ≤ 5*b₁ ∧ b₁ + b₂ ≤ 5*b₂ := by
  have hh : q+2 ≤ 2*q := by omega
  have H (n m b c : ℕ) (hn : n ≤ 2*m) (hb : b ≤ (q+2)*n) (hc : q*m ≤ c) : b ≤ 4*c := by
    calc
      b ≤ (q+2)*n := hb
      _ ≤ (2*q)*(2*m) := Nat.mul_le_mul hh hn
      _ = 4*(q*m) := by ring
      _ ≤ 4*c := Nat.mul_le_mul_left _ hc
  have := H n₂ n₁ b₂ b₁ hn₂ hu₂ hl₁
  have := H n₁ n₂ b₁ b₂ hn₁ hu₁ hl₂
  omega

end Window.Pairs
