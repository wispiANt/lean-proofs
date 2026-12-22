module

public import EH26.LawsTrees

/-! Only realized first-register classes are retained. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d : Nat} (s : Source X k d) (w : s.Sample)

abbrev Class := {i : Nat // ∃ x ∈ w.xs, s.first x.1 = i}

noncomputable def cls (x : Path X) : s.Class w := by
  classical
  have := w.pos
  exact if h : x ∈ w.xs then ⟨s.first x.1,x,h,rfl⟩ else
    ⟨s.first w.xs[0].1,w.xs[0],List.getElem_mem ..,rfl⟩

theorem class_eq {x : Path X} (hx : x ∈ w.xs) :
    (s.cls w x).val = s.first x.1 := by
  classical
  simp [cls,hx]

noncomputable def ledger : Account (Path X) (s.Class w) where
  xs := w.xs
  pos := w.pos
  cls := s.cls w
  ids := (alphabet w.xs (s.cls w)).choose
  unique := (alphabet w.xs (s.cls w)).choose_spec.1
  cover := (alphabet w.xs (s.cls w)).choose_spec.2
  slots := s.slots
  events a := (s.inst a).map (s.event w none)
  seen := by
    intro a ha e he x hx y hy u
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    apply Subtype.ext
    rw [s.class_eq w hx,s.class_eq w hy]
    exact s.sees _ (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem ha,hi⟩)
      _ (w.support _ hx).1 _ (w.support _ hy).1 u

theorem positive (i : s.Class w) : 0 < (s.ledger w).weight i := by
  obtain ⟨x,hx,e⟩ := i.property
  have u : s.cls w x = i := Subtype.ext ((s.class_eq w hx).trans e)
  exact u ▸ freq_p w.xs (s.cls w) x hx

theorem all : (s.ledger w).all = s.times.map (s.event w none) := by
  simp [Account.all,ledger,times,List.map_flatten,Function.comp_def]

theorem instant {a : Nat} (ha : a ∈ s.slots) {i : Nat} (hi : i ∈ s.inst a) : i ∈ s.times :=
  List.mem_flatten.mpr ⟨_,List.mem_map_of_mem ha,hi⟩

def earlier (a : Nat) := ((s.slots.takeWhile (· != a)).map s.inst).flatten

theorem divide {a : Nat} (ha : a ∈ s.slots) :
    ∃ rest, s.times = s.earlier a ++ s.inst a ++ rest := by
  unfold times earlier
  generalize s.slots = as at *
  induction as with
  | nil => contradiction
  | cons b as ih =>
    by_cases e : b = a
    · subst b
      exact ⟨(as.map s.inst).flatten,by simp⟩
    · obtain ⟨rs,t⟩ := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm e))
      exact ⟨rs,by simp [e,t]⟩

abbrev fresh := s.script w (s.mixed w) true
def pre (a : Nat) := (s.fresh w).pre (s.earlier a)
def mid (a : Nat) := (s.fresh w).run (s.inst a)

theorem clock {a : Nat} (ha : a ∈ s.slots) :
    ∃ rest, s.questions w (s.mixed w) true = (s.pre w a ++ s.mid w a) ++ rest := by
  obtain ⟨rs,t⟩ := s.divide ha
  refine ⟨(s.fresh w).run rs,?_⟩
  change (s.fresh w).pre s.times = _
  rw [t,Script.pre_append,Script.pre_append]
  rfl

end EH26.Laws.Source
