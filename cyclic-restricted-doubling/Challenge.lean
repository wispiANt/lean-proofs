module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Restricted doubling in a cyclic group

This is a corrected answer to the minimum problem of Bajnok, arXiv:1305.2141v2,
Conjecture 9, p. 7. The prediction in that conjecture has counterexamples.
-/

open Finset
open scoped Classical
namespace Bajnok

/-- Sums of an element of X and a different element of Y, counted without multiplicity. -/
def wedge {n : ℕ} (X Y : Finset (ZMod n)) : Finset (ZMod n) :=
  ((X ×ˢ Y).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2

/-- An even divisor h of n with 2m−2 an odd multiple of h. For h > 2
require an odd divisor greater than one. -/
def Eligible (n m : ℕ) : Prop :=
  ∃ h k : ℕ, h ∣ n ∧ Even h ∧ 2*m = (2*k+1)*h+2 ∧
    (h = 2 ∨ ∃ v : ℕ, 0 < v ∧ 2*v+1 ∣ h)

/-- For positive m and d this is (2⌈m/d⌉ − 1)d. -/
def cost (m d : ℕ) := (2*((m-1)/d)+1)*d

/-- The least cost among positive divisors of n, the ordinary doubling minimum. -/
def ordinaryMin (n m : ℕ) [NeZero n] :=
  (n.divisors.image (cost m)).min' ⟨_,mem_image_of_mem _ (Nat.one_mem_divisors.mpr (NeZero.ne n))⟩

/-- Take the smaller of the ordinary minimum and the indicated linear bound. -/
noncomputable def answer (n m : ℕ) [NeZero n] :=
  min (ordinaryMin n m) (if Eligible n m then 2*m-4 else 2*m-3)

/-- Among all m-element subsets, the predicted size is attained and none is smaller. -/
theorem restricted_minimum {n m : ℕ} [NeZero n] (lo : 3 ≤ m) (hi : m ≤ n) :
    IsLeast {r | ∃ A : Finset (ZMod n), A.card = m ∧ (wedge A A).card = r} (answer n m) := by
  sorry

end Bajnok
