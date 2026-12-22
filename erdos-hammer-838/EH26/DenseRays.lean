module

public import EH26.DenseFrequent

/-! Supply the fixed-line bound for the actual padded ordinary
history just before its last observation, including dummy times. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws EH25.Geo
open Geo.Words.Game.Marker Observe
open scoped Classical
variable {k d N a : Nat} (S : Band.Source k d) (v : Nat → Rat)

def ray (P : Band.Posterior S.F) (f : Cutting.Line) (x : Point) :=
  flag (decide (Cutting.touches ((marker S P).see x) f))

theorem ray_bound (P : Band.Posterior S.F) (f : Cutting.Line) :
    P.avg (ray S P f) ≤ Geo.Words.Game.Marker.error d := by
  let r := marker S P
  let l := P.xs.filter fun x => decide (P.μ x ≤ maxAtom d)
  have h : total l (Cutting.bad r.see P.μ [f]) ≤ Geo.Words.Game.Marker.error d := by
    simpa [Rat.one_mul] using r.lines P.μ [f] 1 (by decide)
      (by intro; intro; rw [Rat.one_mul]; exact Rat.le_refl)
  rw [show total l _ = _ from conditional_total P.xs _ (Cutting.bad r.see P.μ [f])] at h
  apply Rat.le_trans _ h
  apply total_le
  intro x hx
  change P.μ x * flag (decide (Cutting.touches (r.see x) f)) ≤ _
  by_cases e : Cutting.touches (r.see x) f
  · have a : x ∈ l := by
      cases t : r.see x with
      | none => rw [t] at e; contradiction
      | some u => exact (r.support x u t).1
    simp [Cutting.bad,flag,e,(List.mem_filter.mp a).2,Rat.le_refl]
  · simp [Cutting.bad,flag,e,Rat.le_refl]

end EH26.Dense
