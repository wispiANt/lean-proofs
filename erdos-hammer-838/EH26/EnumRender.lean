module

public import EH26.EnumPattern
public import EH26.RenderDecision

/-! A sufficient reduction to the positive side of the concrete game.
Only the decoder and its semantic equivalence are external to the search. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

namespace Stream

variable {α : Type}

abbrev Decoder (α : Type) := α → List Nat → Option Pattern

def run (decode : Decoder α) (u : α) (n : Nat) :=
  let z := Code.split n
  (decode u (Code.Codec.nat.lists.atIndex z.1)).any fun p => p.trial z.2

def Certified (decode : Decoder α) (u : α) :=
  ∃ xs p, decode u xs = some p ∧ ∃ m, p.Valid m

theorem run_iff (decode : Decoder α) (u : α) :
    (∃ n, run decode u n = true) ↔ Certified decode u := by
  simp only [run,Option.any_eq_true]
  constructor
  · rintro ⟨i,p,h,w⟩
    exact ⟨_,p,h,p.trial_iff.mp ⟨_,w⟩⟩
  · rintro ⟨xs,p,h,t⟩
    obtain ⟨i,e⟩ := Code.Codec.nat.lists.full xs
    obtain ⟨j,w⟩ := p.trial_iff.mpr t
    obtain ⟨n,k⟩ := Code.onto i j
    exact ⟨n,by rw [k]; exact ⟨p,by simp [e,h],w⟩⟩

end Stream

end EH26.Sweep.Scalar.Field.Uni.R.Enum
