module

public import EH26.SpeedCatalog
public import EH26.SpeedGeometry

/-!
Apply the previous sparse comparison unchanged, then eliminate redundant
slot labels. Screening signs additionally needs the four-set condition.
-/

@[expose] public section
namespace EH26.Speed
open Erdos838 Erdos838.Core EH25.Opt EH26.Compress

variable {marked : Family → Prop} {t : Core.Tests} {u : Source}

theorem full_covers : full.Covers marked :=
  fun k _ a ha _ _ hc => ((Family.all_iff k a).mp ha).2.1.subset hc

theorem screened_sound : screened.Sound := fun _ => codes_sublist _ _

def LocalSigns (marked : Family → Prop) :=
  ∀ k, 8 ≤ k → ∀ a ∈ Family.all k, marked a → ∀ c ∈ a.types, Packet c.last c.sign

theorem of_drawn
    (draw : ∀ k, 8 ≤ k → ∀ a ∈ Family.all k, marked a → ∀ c ∈ a.types, Drawn c.last c.sign) :
    LocalSigns marked :=
  fun k hk a ha hm c hc => (draw k hk a ha hm c hc).packet

theorem screened_covers (h : LocalSigns marked) : screened.Covers marked :=
  fun k hk a ha hm c hc => (codes_iff _ _ _).mpr
    ⟨full_covers k hk a ha hm c hc,h k hk a ha hm c hc⟩

end EH26.Speed
