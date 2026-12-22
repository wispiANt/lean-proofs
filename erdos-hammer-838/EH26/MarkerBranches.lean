module

public import EH26.MarkerCodes
public import EH26.MarkerUsage

/-! Exact slot lists for sampling. If each retained representative
had enough atoms in its pre-pruning end block, every slot on this
list supplies the two witnesses needed by EH25.Geo.Split. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

variable {k s : Nat} {H : Schedule k}

namespace Blocks
variable {B : Blocks H} {x y : Nat}

theorem addr (hx : x ≤ B.last) (hs : s ≤ H.slots) :
    B.copy.addr H.clock s x y ↔ y ≤ B.last ∧ B.block s y = B.block s x := by
  constructor
  · intro h
    exact ⟨h.1,(recorded h.1 hx hs).mpr (fun _ lt => addr_read h lt)⟩
  · rintro ⟨hy,e⟩
    refine ⟨hy,fun i hi => ?_⟩
    funext t
    unfold Copy.read
    split
    · next eq => exact past_eq hy hx hs (t:=t) (by omega) e
    · rfl

theorem used :
    B.copy.Uses H.clock s ↔ s < H.slots ∧ ∃ x ≤ B.last, B.Split s x := by
  constructor
  · rintro ⟨x,hx,t,rfl,p⟩
    have v := (reached (B:=B)).mp p
    exact ⟨v.1,x,hx,v.2.2⟩
  · rintro ⟨hs,x,hx,p⟩
    have b := B.small s hs _ hx
    refine ⟨x,hx,H.time s (B.block s x),Schedule.slot_time s b,(reached (B:=B)).mpr ?_⟩
    rw [Reached,Schedule.slot_time s b]
    exact ⟨hs,Schedule.index_time s b,p⟩

theorem slot_exact :
    s ∈ B.copy.slots H.clock ↔ B.copy.Uses H.clock s := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have l : i < B.last := List.mem_range.mp hi
    let a : Arena k 1 (fun _ => B.code) :=
      ⟨H.clock.stop,H.clock.level,fun _ => B.answers,H.clock.order,fun _ _ => B.refinement,
        fun _ _ _ _ _ _ _ _ _ _ _ => by omega⟩
    have d := a.split (r:=0) (by decide) (Nat.lt_succ_self i) l
    exact ⟨i,Nat.le_of_lt l,_,rfl,d.2.1⟩
  · exact B.copy.uses_mem (C:=H.clock) B.refinement s

end Blocks
end EH26.Geo.Words.Game.Marker
