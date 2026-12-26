module

public import ChanPak.Coordinates
public import PaperLib.Geometry.Convex.MixedVolume.Basic

@[expose] public section


noncomputable section
open Set
open scoped Classical
namespace ChanPak

def mixed {n : ℕ} (K L C : Set (E n)) : ℝ :=
  Convex.mixedVolume (fun i : Fin n => if i.val = 0 then K else if i.val = 1 then L else C)

def Reduction (P Q : Marked) : Prop :=
  let m := padSize P Q
  ∃ (U V : Marked) (e : Fin (2*m) ≃ Idx U V),
    size U = m ∧ size V = m ∧ count U = count P ∧ count V = count Q ∧
    deleted U = deleted P ∧ deleted V = deleted Q ∧ Geometric U V m ∧
    let K := body e 2 1 1
    let L := body e 1 2 1
    let C := body e 1 1 0
    0 < mixed K K C ∧ 0 < mixed K L C ∧ 0 < mixed L L C ∧
    (mixed K L C ^ 2 = mixed K K C * mixed L L C ↔ CRLE P Q)

end ChanPak
