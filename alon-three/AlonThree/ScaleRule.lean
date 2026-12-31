module

public import Transversals.Scales

@[expose] public section

/-!
# Choosing scales for the descent

Use the Bucić–Codex integer potential at twice the growth parameter. The
shift by v + 2 leaves room for the required failure exponent 2^(2v)
even if rounding the final order loses two bits in the child size.
-/

namespace AlonThree.Plan
open Nested.Numbers

noncomputable def z (D E v y : ℕ) : ℕ := loss D E v y - (v+2)

variable {b C D E v y : ℕ}

/-- Bounds at every recursive call, including the root. The upper bound
on z is independent of the order parameter y. -/
theorem z_bounds (D E : ℕ) (hv : 100 ≤ v) (height : v^8 ≤ y) :
    2000*v^2 ≤ z D E v y ∧ z D E v y + 2*v + 2 ≤ y ∧ z D E v y ≤ v^(D+16) := by
  obtain ⟨lo, hi, cap⟩ := loss_bounds (D := D) (E := E) hv height
  have := Nat.le_self_pow (by decide : 2 ≠ 0) v
  unfold z
  omega

/-- At the terminal scale the whole allowance can be spent. -/
theorem z_stop (D E : ℕ) (hv : 100 ≤ v) (height : v^8 ≤ y) (stop : y ≤ v^10) :
    z D E v y + 2*v + 2 = y := by
  have bound := loss_stop (D := D) (E := E) hv height stop
  have := (loss_bounds (D := D) (E := E) hv height).1
  have := Nat.le_self_pow (by decide : 2 ≠ 0) v
  unfold z
  omega

/-- One recursive call. All scale parameters are fixed before the
permutations or the number of terminal copies are chosen. -/
structure Step (b C D E v y τ : ℕ) : Prop where
  low : v^8 ≤ τ
  high : τ ≤ v^(2*(D+16))
  log_size : 10*b*τ+2 ≤ y-τ
  height : (C*v)^8 ≤ y-τ
  smaller : y-τ < y
  grows : v < C*v
  large : Large (2*b) C D E (C*v)
  budget : z D E (C*v) (y-τ) + 2000*v^2 ≤ z D E v y + τ/v^4

theorem step (gr : Growth (2*b) C D E) (q : Large (2*b) C D E v)
    (level : v^10 < y) : Step b C D E v y (quota (2*b) D v y) := by
  let τ := quota (2*b) D v y
  have rule := sharp_rule gr q level
  have hv := q.pos
  have hb := gr.pos
  have big := q.big
  have low : v^8 ≤ τ := by
    apply le_min
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      calc
        _ ≤ v^8*v := Nat.mul_le_mul_left _ (by omega)
        _ = v^9 := (pow_succ v 8).symm
        _ ≤ v^10 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ y := level.le
  have mult : τ ≤ b*τ := Nat.le_mul_of_pos_left _ (by omega)
  have few : 20*(b*τ) ≤ y := by
    rw [show 20*(b*τ) = 10*(2*b)*τ by ring]
    exact rule.few
  have many : v ≤ τ := (Nat.le_self_pow (by decide : 8 ≠ 0) v).trans low
  have grow : v < C*v := by
    have := gr.high
    have := Nat.mul_le_mul_right v (by omega : 2 ≤ C)
    omega
  have height : (C*v)^8 ≤ y-τ := by
    have := rule.step.raise
    omega
  refine ⟨low, min_le_left _ _, ?_, height, ?_, grow, q.up grow.le, ?_⟩
  · change 10*b*τ+2 ≤ y-τ
    rw [mul_assoc]
    omega
  · change y-τ < y
    omega
  · have jump := rule.next (y-τ) le_rfl (Nat.le_succ _)
    have := (loss_bounds (D := D) (E := E) (by omega : 100 ≤ C*v) height).1
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (C*v)
    change z D E (C*v) (y-τ) + 2000*v^2 ≤ z D E v y + τ/v^4
    change loss D E (C*v) (y-τ) + 2000*v^2 ≤ loss D E v y + τ/v^4 at jump
    unfold z
    omega

end AlonThree.Plan
