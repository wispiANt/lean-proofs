module

public import EH26.ObserveMismatch

/-! Deterministic overlap criterion for dense choices. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap)
namespace Dense
variable {t i : Nat} (A : Dense P t i)

theorem miss_mass {x} (hx : x ∈ P.xs) :
    total A.channel.options (fun a =>
      A.channel.base a * A.channel.rate x a * bit (a.2 ≠ 0)) =
        P.μ x * (A.missed x/A.u (P.square t i x)) := by
  let w := P.μ x/A.u (P.square t i x)
  have e : ∀ a : Answer, A.channel.base a * A.channel.rate x a * bit (a.2 ≠ 0) =
      bit (A.extra x a.1.1 = a.2) *
        (a.1.2 * bit (A.intervals.sees x a.1.1 ∧ ¬ A.labels.sees x a.1.1) * w) := by
    intro a
    change a.1.2 * (if A.allowed x a then w else 0) * bit _ = _
    have p := (P.track_bound hx A.active).1
    unfold allowed extra Posterior.supplement bit
    grind
  rw [total_eq _ _ _ (fun a _ => e a)]
  simp only [channel,grid_sum,delta List.nodup_range (A.range hx _)]
  have g := A.difference hx
  rw [Law.mean,sum_total] at g
  rw [total_right,g]
  unfold w
  rw [Rat.div_def,Rat.div_def]
  grind

theorem flag_eq : A.flag = P.avg (fun x => A.missed x/A.u (P.square t i x)) := by
  rw [flag,chance,Channel.publicLaw,mean_law]
  have e (a : Answer) :
      A.channel.base a * A.channel.mass a * bit (a.2 ≠ 0) =
        total P.xs (fun x => A.channel.base a * A.channel.rate x a * bit (a.2 ≠ 0)) := by
    rw [total_right,total_mul]; rfl
  rw [total_eq _ _ _ (fun a _ => e a),total_swap]
  exact total_eq _ _ _ (fun _ hx => A.miss_mass hx)

end Dense
end EH26.Observe
