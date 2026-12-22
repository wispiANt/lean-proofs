module

public import EH26.CompressTransfer

/-!
A call to the existing optimizer with a smaller catalog. It uses the
original rational geometric hypotheses plus downward closure of
markedness on nonempty sublists, and the same mesh error bound.
-/

@[expose] public section
namespace EH26.Compress
open Erdos838 Erdos838.Core EH25.Opt

/-- Only needed for families in the original catalog. -/
def Hereditary (marked : Family → Prop) :=
  ∀ k, 8 ≤ k → ∀ a ∈ Family.all k, marked a →
    ∀ b ∈ Family.all k, b.types.Sublist a.types → marked b

end EH26.Compress
