module

public import EH26.ObservePotential

/-! A dense band spends at least τ/4 in dyadic potential.
The bound uses only disjointness of comparable cell intervals. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


def energy (P : Posterior F) := P.avg (fun x => Potential.value (P.μ x))

theorem energy_nn (P : Posterior F) : 0 ≤ energy P :=
  P.nn (fun _ hx => Potential.nn (P.pos _ hx) (unit_atom _ hx))

theorem nonincrease (S : Stage P) {j} (h : Occurs S.law j) {x}
    (m : x ∈ (S.after j).xs) :
    P.μ x ≤ (S.after j).μ x * S.C.width x ∧ P.μ x ≤ (S.after j).μ x := by
  have y := (S.after j).pos _ m
  have u := (S.range h).2.2
  have p := S.C.pos _ ((S.range h).1.subset m)
  have t := S.C.unit _ ((S.range h).1.subset m)
  have a := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (Rat.mul_pos y p))
  have b := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt y)
  have := S.factor h m
  grind

theorem spend (S : Stage P) :
    P.avg (fun x => 1-S.C.width x) + S.law.mean (fun j => energy (S.after j)) ≤ energy P := by
  rw [← S.marginal (fun x => 1-S.C.width x),energy,← S.marginal (fun x => Potential.value (P.μ x)),
    ← Law.add]
  apply mono
  intro j h
  rw [energy,← Posterior.add]
  apply Posterior.mono
  intro x hx
  have m := (S.range h).1.subset hx
  exact Potential.step (P.pos _ m) ((S.after j).pos _ hx) (S.C.unit _ m) (nonincrease S h hx).1

theorem energy_le (S : Stage P) :
    S.law.mean (fun j => energy (S.after j)) ≤ energy P := by
  have a := P.nn (f:=fun x => 1-S.C.width x) (fun x hx => by have := S.C.unit _ hx; grind)
  have := spend S
  grind

namespace Dense
variable {i t : Nat} (A : Dense P t i)

theorem comparable {x y} (hx : x ∈ P.xs) (hy : y ∈ P.xs) :
    P.comparable t i x y ≤ (1 - A.u (P.square t i x)) + (1 - A.u (P.square t i y)) := by
  have := A.intervals.lower x hx
  have := A.intervals.lower y hy
  have := A.intervals.upper x hx
  have := A.intervals.upper y hy
  rw [Posterior.comparable,bit]
  split
  · rename_i e
    rcases e with e|e
    · have := A.intervals.apart x hx y hy e; grind
    have := A.intervals.apart y hy x hx e; grind
  grind

theorem gain {τ : Rat} (many : 8 ≤ (t:Rat)*τ) (high : τ ≤ P.density i) :
    τ ≤ 4*P.avg (fun x => 1-A.channel.width x) := by
  let f := fun x => 1 - A.u (P.square t i x)
  have h : P.double (P.comparable t i) ≤ P.double (fun x y => f x + f y) :=
    P.double_mono fun _ hx _ hy => A.comparable hx hy
  rw [P.double_add] at h
  simp only [Posterior.double,P.const] at h
  have a := P.dense A.grid i
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr A.grid)
  have b := Rat.mul_le_mul_of_nonneg_left high (Rat.natCast_nonneg (a:=t))
  have u := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=t))
  change (t:Rat)*τ ≤ (t:Rat)*(4*P.avg f)
  unfold Posterior.double at a
  grind

theorem debit {τ : Rat} (many : 8 ≤ (t:Rat)*τ) (high : τ ≤ P.density i) :
    τ + 4*(Stage.observe A).law.mean (fun j => energy ((Stage.observe A).after j)) ≤ 4*energy P := by
  have e : τ ≤ 4*P.avg (fun x => 1-(Stage.observe A).C.width x) := A.gain many high
  have := spend (Stage.observe A)
  grind

end Dense
end EH26.Observe
