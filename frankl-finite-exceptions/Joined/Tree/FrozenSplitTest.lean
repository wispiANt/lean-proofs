module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Joined.Tree.FrozenPairWeightedMean
public import Joined.Tree.PrivateThresholds

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- The frozen trial is precisely the union of its feasible passing
splits after retaining each artificial bottom test. The unfolded
test applies to the actual finite clipped pair law. -/
theorem frozen_pair_threshold_as_split {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (test : Row n → Prop) (z : ℤ)
    (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (hmono : ∀ i j, max (-(M : ℤ)) (z-L) ≤ i → i ≤ j → j ≤ min (L : ℤ) (z+M) →
      (z-i = -(M : ℤ) ∨
        test (chainBlock σ τ ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i))) →
      (z-j = -(M : ℤ) ∨
        test (chainBlock σ τ ((K : ℤ)+j).toNat ((g : ℤ)-j).toNat K g (z-j)))) :
    frozenPairTrial σ τ K g M L test z ↔
      ∃ i ∈ Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M)),
        (i = -(M : ℤ) ∨ test (chainPool σ τ K g i)) ∧
        (z-i = -(M : ℤ) ∨ test (chainBlock σ τ ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i))) := by
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min (L : ℤ) (z+M)
  have hfit : lo ≤ hi := by
    have h := mem_Icc.mp hz
    dsimp [lo,hi]
    omega
  let P (i : ℤ) := i = -(M : ℤ) ∨ test (chainPool σ τ K g i)
  let Q (i : ℤ) := z-i = -(M : ℤ) ∨ test (chainBlock σ τ ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i))
  unfold frozenPairTrial
  rw [sub_neg_eq_add]
  exact greedy_trial_sentinel_iff lo hi hfit P Q hmono

end WindowTree
