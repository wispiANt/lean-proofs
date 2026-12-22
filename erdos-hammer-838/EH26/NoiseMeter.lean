module

public import EH26.NoiseQuestion

/-! Move from conditional threshold fees to realized-label charges
along full clock trajectories. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {k d : Nat} {F : Frame k d} {X : Type}

def actual (M : Machine F X) (s : State F X) (f : State F X → Point → Rat) (z : Trace) :=
  total (List.range z.1.length) (fun i => f (M.atTime s z i) z.2)

theorem expected (M : Machine F X) (s : State F X) (n : Nat) (f : State F X → Point → Rat) :
    M.meter s (fun b => b.1.avg (f b)) n = (M.run s n).mean (actual M s f) := by
  induction n generalizing s with
  | zero =>
    rw [Machine.meter,← (M.run s 0).constant 0]
    apply congr_mean
    intro z hz
    rw [actual,(M.valid hz).1,List.range_zero,total]
  | succ n ih =>
    rw [Machine.meter,M.fold]
    have a (j z) : actual M s f (Machine.cons j z) =
        f s z.2 + actual M (M.step s j) f z := by
      simp only [actual,Machine.cons,List.length_cons,List.range_succ_eq_map,total,mapped]
      rfl
    simp only [a,Law.add,ih,M.marginal]
    exact congrArg (· + _) ((M.turn s).marginal (f s)).symm

end EH26.Noise.Side
