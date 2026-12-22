module

public import EH26.ObserveSchedule

/-! Remove the public sample from the local flag test. The exact cost is
the mass-weighted missed fraction of the corresponding interval. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap)
namespace Dense
variable {t i : Nat} (A : Dense P t i)

def late (x : Point) := if A.intervals.start x ≤ A.labels.start x then A.labels.start x else A.intervals.start x
def early (x : Point) :=
  let r := A.intervals.start x+A.u (P.square t i x)
  let s := A.labels.start x+A.p x
  if r ≤ s then r else s
def common (x : Point) := if A.late x ≤ A.early x then A.early x - A.late x else 0
def missed (x : Point) := A.u (P.square t i x) - A.common x

theorem overlap {x} (hx : x ∈ P.xs) :
    A.samples.mean (fun y => bit (A.intervals.sees x y ∧ A.labels.sees x y)) =
      A.common x := by
  have e : (fun y => bit (A.intervals.sees x y ∧ A.labels.sees x y)) =
      (fun y => bit (A.late x ≤ y ∧ y < A.early x)) := by
    funext y
    apply congrArg bit
    simp only [late,early,Intervals.sees,decide_eq_true_eq]
    grind
  rw [e]
  have l : A.late x ∈ A.cuts := by
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,?_⟩
    simp only [late,List.mem_cons]
    grind
  have u : A.early x ∈ A.cuts := by
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,?_⟩
    simp only [early,List.mem_cons]
    grind
  have a := A.intervals.lower x hx
  have b := A.intervals.upper x hx
  by_cases h : A.late x ≤ A.early x
  · have w := (thresholds A.cuts).choose_spec.2 _ l _ u
      (by unfold late; grind) h (by simp only [early]; split <;> grind)
    rw [samples,w,common]
    grind
  have z : (fun y => bit (A.late x ≤ y ∧ y < A.early x)) = fun _ => 0 :=
    funext fun y => bit_no (by grind)
  rw [z,Law.constant,common]
  grind

theorem difference {x} (hx : x ∈ P.xs) :
    A.samples.mean (fun y => bit (A.intervals.sees x y ∧ ¬ A.labels.sees x y)) =
      A.missed x := by
  have e (y : Rat) : bit (A.intervals.sees x y ∧ ¬ A.labels.sees x y) +
      bit (A.intervals.sees x y ∧ A.labels.sees x y) = bit (A.intervals.sees x y) := by
    unfold bit; grind
  have u := A.width hx
  have b := A.overlap hx
  have v := A.samples.add (fun y => bit (A.intervals.sees x y ∧ ¬ A.labels.sees x y))
    (fun y => bit (A.intervals.sees x y ∧ A.labels.sees x y))
  simp only [e,u,b] at v
  unfold missed
  grind

end Dense
end EH26.Observe
