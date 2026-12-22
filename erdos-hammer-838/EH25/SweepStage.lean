module

public import EH25.SweepReport

/-! Typed instantiation of a level by an actual finite menu and a
strategy on a list of physical positions. -/

@[expose] public section
namespace EH25.SweepPhysical
open SweepOnline
variable {P A B H Z Y : Type}

structure Stage (P A : Type) where
  History : Type
  Move : Type
  Letter : Type
  Index : Type
  Value : Type
  prior : Letter → A
  extend : A → Letter
  legal : ∀ a, prior (extend a) = a
  back : Bool
  d : Nat
  alphabet : List Letter
  dummy : Letter
  full : ∀ b, b ∈ alphabet
  indices : List Index
  eq : DecidableEq Index
  covers : ∀ j, j ∈ indices
  values : List Value
  padding : Value
  exhaustive : ∀ c, c ∈ values

namespace Stage
variable (l : Stage P A)

def level : Level A :=
  let _ : Inhabited l.Value := ⟨l.padding⟩
  let _ : DecidableEq l.Index := l.eq
  { State := Cursor P l.History, Letter := l.Letter, Color := l.Index → l.Value
    back := l.back, d := l.d, prior := l.prior
    alphabet := l.alphabet, dummy := l.dummy, full := l.full
    padding := fun _ => l.padding, palette := maps l.values l.indices
    exhaustive := by
      intro f
      obtain ⟨g,hg,eq⟩ := maps_mem l.values l.exhaustive l.indices f
      exact (show g = f from funext fun j => eq j (l.covers j)) ▸ hg }

abbrev Out (Y : Type) := Marks Y P l.History l.Letter (l.Index → l.Value) l.d
abbrev Trace := List (Visit P l.Move l.Letter)
abbrev Tests (Y : Type) := Menu Y l.Move A l.Letter l.Index l.Value

structure Policy where
  start : l.History
  propose : l.History → P → l.Move
  save : l.History → P → l.Move → l.Letter → l.History

def field (r : P → A) (pol : l.Policy) : Field P l.History l.Move A l.Letter where
  propose := pol.propose
  save := pol.save
  record := r
  prior := l.prior
  filler := fun p => l.extend (r p)
  legal := fun p => l.legal (r p)

variable [DecidableEq P]

def records : l.Trace → P → l.Letter
  | [], _ => l.dummy
  | v::vs, p => if p = v.pos then v.reply else records vs p

theorem records_at (vs : l.Trace) (nd : (vs.map Visit.pos).Nodup) (v)
    (hv : v ∈ vs) : l.records vs v.pos = v.reply := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hv with rfl|m
    · simp [records]
    have ne : v.pos ≠ w.pos := fun e => notin (List.mem_map.mpr ⟨v,m,e⟩)
    simpa [records,ne] using ih rest m

noncomputable def nextInput (i : Input Y P A) (r : P → A) (pol : l.Policy) :
    Input (l.Out Y) P l.Letter where
  point := fun x => i.point ((l.field r pol).old i x)
  label := Prod.snd
  fallback := Program.filler (l := l.level) ([],pol.start)

def seen (i : Input Y P A) (r : P → A) (pol : l.Policy) (vs : l.Trace)
    (es : List (l.Out Y)) : Prop :=
  (((orient l.back es).map ((l.field r pol).observe i)).map (Field.strip i)).Sublist vs

def retained (i : Input Y P A) (r : P → A) (pol : l.Policy) (t : l.Tests Y)
    (old : List Y → Prop) (vs : l.Trace) (es : List (l.Out Y)) : Prop :=
  let q := l.field r pol
  old (es.map (q.old i)) ∧ q.Coherent i t (orient l.back es) ∧ l.seen i r pol vs es ∧
    ∀ e ∈ es, i.label (q.old i e) = l.prior e.2

end Stage

theorem Input.Ready.orient_ready {i : Input Y P A} {r : P → A} {ps : List P}
    {bs : List (List Y)} (h : i.Ready r ps bs) (back : Bool) :
    i.Ready r (orient back ps) (orient back bs) := by
  have mem (b) (m : b ∈ orient back bs) : b ∈ bs := by
    cases back <;> simpa [orient] using m
  refine ⟨fun b hb => h.complete b (mem b hb),?_,fun b hb => h.records b (mem b hb)⟩
  intro ys p
  have pick := p.orient_picks back
  rw [orient_twice] at pick
  have sub := h.positions _ pick
  rw [orient_map] at sub
  apply (orient_iff (back := back)).mp
  rw [orient_twice]
  exact sub

end EH25.SweepPhysical
