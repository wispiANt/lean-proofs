module

public import EH26.PruningLocal

/-! Redraw one coordinate at a fixed entrance key. Finite exchange
moves the redraw to the other side of a two-variable score. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Registers EH25.Geo
open Geo.Words.Game.Marker
open scoped Classical
variable {X Y : Type} (D : Dist X) (q : X → Y) (f : X → X → Rat)

theorem dist_diff (r s : X → Rat) :
    D.mean (fun x => r x + -1*s x) = D.mean r + -1*D.mean s := by
  rw [D.add,D.scale]

theorem diff_zero {a b : Rat} (h : a + -1*b ≤ 0) : a ≤ b := by grind

theorem flip (y : Y) :
    D.mean (fun x => if q x = y then (conditioned D q y).mean (f x) else 0) =
    D.mean (fun x => if q x = y then (conditioned D q y).mean (fun z => f z x) else 0) := by
  rw [← conditional_mean D q y (fun x => (conditioned D q y).mean (f x)),
    ← conditional_mean D q y (fun x => (conditioned D q y).mean fun z => f z x),
    (conditioned D q y).exchange (conditioned D q y) f]

private theorem single (u : Y) (r : Rat) {ys : List Y} (nd : ys.Nodup) (hu : u ∈ ys) :
    total ys (fun y => if u = y then r else 0) = r := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [total]
    rcases List.mem_cons.mp hu with h|h
    · subst y
      have t := total_eq ys (fun y => if u = y then r else 0) (fun _ => 0)
        (fun y hy => if_neg (fun e : u = y => a (e.symm ▸ hy)))
      rw [t,total_const,if_pos rfl,Rat.mul_zero,Rat.add_zero]
    rw [if_neg (show u ≠ y from fun e => a (e ▸ h)),ih b h,Rat.zero_add]

theorem whole (r : X → Rat) :
    total (Geo.Words.Game.Render.unique (D.atoms.map q)) (fun y => D.mean (fun x => if q x = y then r x else 0)) =
      D.mean r := by
  rw [← D.sum _ (fun x y => if q x = y then r x else 0)]
  apply Cells.mean_congr
  intro x hx
  exact single _ _ (Geo.Words.Game.Render.distinct _).1 (((Geo.Words.Game.Render.distinct _).2 _).mpr (List.mem_map_of_mem hx))

end EH26.Packets
