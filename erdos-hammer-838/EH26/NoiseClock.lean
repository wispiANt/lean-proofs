module

public import EH26.NoiseSum
public import EH26.ObserveSchedule

/-! Simultaneous selection bound at all sufficiently large exponents.
Apply to the padded clock at any fixed number of slots. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Cells.Grid Param
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d}

theorem Run.length (R : Run F X T) : R.S.times.length ≤ F.q*R.n := by
  have sub : R.S.times ⊆ List.range (F.q*R.n) := by
    intro i hi
    rw [List.mem_range,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul F.many).mp (R.time hi)
  simpa only [List.length_range] using Geo.cover R.S.nd sub

theorem Run.small_code (R : Run F X T) (size : T+1 ≤ d)
    (i) (x) (hx : Occurs R.S.L x) : R.S.cell i x < d^2 :=
  Nat.lt_of_lt_of_le ((R.book (R.M.atTime R.s x (i/F.q))).small (i%F.q) x.2
    (R.M.label hx _)) (Nat.pow_le_pow_left size 2)

theorem uniform (k B C : Nat) :
    Eventually fun d => ∀ S : Band.Source k d, ∀ X : Type, ∀ T : Nat, ∀ R : Run S.F X T,
      T ≤ largest B d → 6 ≤ C → 2*R.n ≤ C*Param.cutoff d →
      0 < sampleSize d ∧ sampleSize d ≤ S.F.q ∧
        R.S.Quiet R.w (R.M.charge R.s) (sampleSize d) := by
  apply ((selection k B C).and (subpower B 2 0 1)).map
  intro d h S X T R mesh room short
  obtain ⟨sel,z⟩ := h
  rw [Nat.pow_zero,Nat.mul_one,Nat.pow_one] at z
  have p : 0 < largest B d := Nat.pow_pos (by decide)
  have size : T+1 ≤ d := by omega
  exact sel S Trace R.S R.w rfl
    (Nat.le_trans R.length (Nat.mul_le_mul_left S.F.q (show R.n ≤ C*Param.cutoff d by omega)))
    (fun i _ => R.small_code size i) ⟨R.comparison size mesh room short⟩ _
    R.calibrated

end EH26.Noise
