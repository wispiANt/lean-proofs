module

public import EH26.DenseDecorate
public import EH26.DenseLight

/-! Per-slot light exceptions, integrated over the actual history,
and the exact projection from the mixed empirical sample. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Observe
open Geo.Words.Game.Marker EH25.Geo
variable {k d : Nat} {X : Type} (S : Band.Source k d)

variable (v : Nat → Rat)

open Laws Laws.Source

theorem project {s : Laws.Source X k d} (w : s.Sample) (f : Laws.Path X → Rat) :
    (empirical (s.mixed w).ys (s.mixed w).pos).mean (fun y => f y.1) =
    (empirical w.xs w.pos).mean f := by
  rw [empirical_mean,empirical_mean]
  change ((grid w.xs (List.range s.F.q) Prod.mk).length:Rat)⁻¹ *
    total (grid w.xs (List.range s.F.q) Prod.mk) (fun y => f y.1) = _
  rw [grid_len,grid_sum]
  simp only [List.length_range,total_const,total_mul,Rat.natCast_mul]
  have p := Rat.natCast_pos.mpr w.pos
  have q := Rat.natCast_pos.mpr s.F.many
  apply mul_cancel_p _ (Rat.mul_pos p q)
  rw [Rat.mul_comm _ ((w.xs.length:Rat)*s.F.q),← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos p q)),Rat.one_mul,
    Rat.mul_comm ((w.xs.length:Rat)⁻¹) (total w.xs f),← Rat.mul_assoc,
    Rat.mul_assoc (total w.xs f) _ (w.xs.length:Rat),
    Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.mul_one,Rat.mul_comm]

theorem marginal {s : Laws.Source X k d} (w : s.Sample) (f : X → Rat) :
    (empirical (s.mixed w).ys (s.mixed w).pos).mean (fun y => f y.1.1) =
      s.L.mean f := (project w (fun z => f z.1)).trans (w.marginal f)

end EH26.Dense
