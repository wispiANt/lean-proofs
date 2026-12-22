module

public import Std

/-! Rational verification of the finite optimization.
The entropy and geometric inputs are parameters. -/

@[expose] public section
namespace Erdos838.Core

structure Sample where
  S : Rat
  N : Rat

def Sample.ratio (x : Sample) := x.N / x.S^2

def error (B L E δ : Rat) := B*(8+32*L)*E + 16*B*L*δ


def stages (ε : Rat) : Nat := (8/ε).floor.toNat + 9

theorem stages_ok (ε : Rat) (h : 0 < ε) :
    8 ≤ stages ε ∧ 4/(stages ε : Rat) < ε/2 := by
  have k : 8 ≤ stages ε := by unfold stages; omega
  have kp : 0 < (stages ε : Rat) := Rat.natCast_pos.mpr (by omega)
  have h₁ := Rat.lt_floor_add_one (8/ε)
  have h₂ : (8/ε).floor + 1 ≤ (stages ε : Int) := by unfold stages; omega
  have h₃ := Rat.intCast_le_intCast.mpr h₂
  rw [Rat.intCast_natCast] at h₃
  have h₄ : 8/ε < (stages ε : Rat) := by grind
  have h₅ := (Rat.div_lt_iff h).mp h₄
  refine ⟨k, (Rat.div_lt_iff kp).mpr ?_⟩
  apply Rat.lt_of_mul_lt_mul_right (c:=2) _ (by decide)
  rw [Rat.mul_comm (ε/2), Rat.mul_assoc, Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0)]
  grind

structure Grid where
  first : Rat
  rest : List Rat


/-- Strict lower tests for the limsup, strict upper tests for the liminf.
No assumption that either endpoint is rational or that a minimum is attained. -/
structure Tests where
  belowSup : Rat → Prop
  aboveInf : Rat → Prop

def Encloses (T : Tests) (I : Rat × Rat) : Prop :=
  (∀ q, T.aboveInf q → I.1 ≤ q) ∧ (∀ p, T.belowSup p → p ≤ I.2)

end Erdos838.Core
