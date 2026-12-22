module

public import EH26.MarkerTests

/-! The finite common-data theorem in terms of end-of-slot records.
No strategy, game win, or validity of a decorated tree is among the
inputs. The assumptions about the partition are individual passive
non-incidences with the eligible list at the actual piece. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt RealPlane

variable {k : Nat} {H : Schedule k} {D P Ω : Type} {S : System D}

theorem Blocks.passive {B : Blocks H} {s x : Nat} (hs : s < H.slots) (hx : x ≤ B.last)
    (p : ¬B.copy.Active H.clock s (B.copy.addr H.clock s x)) : ¬B.Split s x := by
  intro split
  have b := B.small _ hs _ hx
  apply p
  refine ⟨x,self_addr (a:=B.copy) hx H.clock s,H.time s (B.block s x),Schedule.slot_time s b,?_⟩
  apply (Blocks.reached (B:=B)).mpr
  rw [Blocks.Reached,Schedule.slot_time s b]
  exact ⟨hs,Schedule.index_time s b,split⟩

structure Registered (R : Register P Ω S) (i : Nat) (B : Blocks H)
    (F : Cells) (rep : Nat → Ω) (menu : Nat → Nat → List (D → Prop)) : Prop where
  group : B.group < S.groups
  labels : F.Labels B
  clear : F.Clear B
  first : R.theta H.slots 0 (rep 0) = i
  shared : R.Revealed B rep
  terminal : ∀ x ≤ B.last,
    S.point (R.terminal (rep x)) = embed (F.point x) ∧
    S.band (R.terminal (rep x)) B.group = constantBand (F.band x) (F.gap x)
  eligible : ∀ s < H.slots, ∀ x ≤ B.last, ¬B.Split s x →
    ((F.draw H).path (R.data H rep)).test H.clock B.copy S s x ∈ menu s x
  safe : ∀ s < H.slots, ∀ x ≤ B.last, ¬R.bad s H.slots (rep x) (menu s x)

variable {R : Register P Ω S} {i : Nat} {B : Blocks H} {F : Cells} {rep : Nat → Ω}
    {menu : Nat → Nat → List (D → Prop)}

theorem Registered.observed (h : Registered R i B F rep menu) (hn : 0 < H.slots) :
    Observed k H.clock S (R.piece 0 R.start i) B.copy (F.draw H) (R.data H rep) := by
  refine ⟨Blocks.valid h.group,B.flattened,h.labels.support,h.clear.drawing,
    R.first hn h.first,fun _ hs _ hx _ hy => h.shared.shared hs hx hy,
    fun _ hs x _ => R.next hs (rep x),?_,Register.stable (menu:=menu) ?_ h.safe⟩
  · intro x hx
    change S.point (R.datum H.slots H.slots (rep x)) = _ ∧
      S.band (R.datum H.slots H.slots (rep x)) _ = _
    rw [R.last]
    exact h.terminal _ hx
  · intro s hs x hx p
    exact h.eligible _ hs _ hx (Blocks.passive hs hx p)

theorem Registered.retained (h : Registered R i B F rep menu) (hn : 0 < H.slots) :
    ∃ p, Retained k H.clock S (R.piece 0 R.start i) B.copy p :=
  ⟨_,(h.observed hn).retain⟩

end EH26.Geo.Words.Game.Marker
