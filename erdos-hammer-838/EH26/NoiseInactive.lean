module

public import EH26.NoiseShape

/-! Non-branching preliminary channels, including randomized questions,
are admissible on the same footing as ordinary deterministic tests. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
variable {k d : Nat} {F : Frame k d} {P : Posterior F}

def inactive (S : Stage P) (T : Nat) (no : ∀ r x, S.cell r x = 0)
    (price : ∀ r, r < F.q → ∀ x, x ∈ P.xs → S.price r x = 1) : Shape S T where
  small := by intros; rw [no]; exact Nat.pow_pos (Nat.succ_pos _)
  inactive _ _ _ := no _ _
  bin _ _ := 0
  bound := by intros; omega
  ordered := by intros; exact Nat.le_refl _
  read := by intros; rw [no,no]
  left _ _ := 0
  range := by intro r hr x hx; rw [price r hr x hx,Rat.zero_add]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  packed := by
    intro r x _ y _ _ _ _ lt
    rw [no,no] at lt; contradiction
  stat _ _ := 0
  bounded _ _ := by grind
  moment := by
    intro r hr f
    simp only [Rat.mul_zero,Posterior.const,Law.constant,Rat.zero_add]
    rw [← P.const 0]
    apply total_eq
    intro x hx
    dsimp only
    rw [price r hr x hx]
    grind

end EH26.Noise
