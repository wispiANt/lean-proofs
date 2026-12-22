module

public import EH26.SweepReachable
public import EH26.SweepTrack

/-! Explicit enumeration of reachable states for the index-logic compiler. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepCodes
variable {X Y : Type}

structure Small (X : Type) where
  m : DFA X
  eq : DecidableEq m.Q
  enum : Enum m.Q

namespace DFA
variable (d : DFA X) [DecidableEq d.Q] (alphabet : List X)

def live := {q : d.Q // q ∈ d.reach alphabet}

def node (states : List d.Q) (h0 : d.start ∈ states) (q : d.Q) : {q : d.Q // q ∈ states} :=
  match h : states.find? (fun x => decide (x = q)) with
  | some x => ⟨x,List.mem_of_find?_eq_some h⟩
  | none => ⟨d.start,h0⟩

theorem node_val (states : List d.Q) (h0 : d.start ∈ states) (q : d.Q) (hq : q ∈ states) :
    (d.node states h0 q).val = q := by
  rw [node]
  split
  next x h =>
    have e := List.find?_some h
    exact of_decide_eq_true e
  next h => simpa using List.find?_eq_none.mp h q hq

/-- Capture a precomputed list in the transition function. Returning
the stored representative bounds the depth of function closures. -/
@[noinline] def restrict (states : List d.Q) (h0 : d.start ∈ states) : Small X where
  m := {
    Q := {q : d.Q // q ∈ states}
    size := states.attach.length
    cover := coverList states.attach (fun _ => List.mem_attach _ _)
    start := ⟨d.start,h0⟩
    step q x := d.node states h0 (d.step q.val x)
    final q := d.final q.val
  }
  eq := by change DecidableEq {q : d.Q // q ∈ states}; infer_instance
  enum := ⟨states.attach,fun _ => List.mem_attach _ _⟩

def trim : Small X := d.restrict (d.reach alphabet) (d.reach_ok alphabet).2.2

theorem trim_accepts (xs : List X) (over : Over (fun x => x ∈ alphabet) xs) :
    (d.trim alphabet).m.accepts xs = d.accepts xs := by
  have loop (q : d.live alphabet) :
      (d.trim alphabet).m.fromState q xs = d.fromState q.val xs := by
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hx,hs⟩ := (over_cons _ _ _).mp over
      change (d.trim alphabet).m.fromState (d.node (d.reach alphabet) (d.reach_ok alphabet).2.2 (d.step q.val x)) xs =
        d.fromState (d.step q.val x) xs
      erw [ih hs]
      rw [node_val _ _ _ _ ((d.reach_ok alphabet).1 _ q.property x hx)]
  exact loop ⟨d.start,(d.reach_ok alphabet).2.2⟩

end DFA

namespace Small

def decideFunc (e : Enum X) : DecidableEq (X → Bool) := fun f g =>
  if h : e.list.all (fun x => decide (f x = g x)) = true then
    .isTrue (funext fun x => of_decide_eq_true (List.all_eq_true.mp h x (e.all x)))
  else .isFalse (fun eq => h (by simp [eq]))

def combine (a b : Small X) (op : Bool → Bool → Bool) : Small X :=
  ⟨a.m.combine b.m op,by
    letI := a.eq
    letI := b.eq
    change DecidableEq (a.m.Q × b.m.Q)
    infer_instance,a.enum.prod b.enum⟩

def neg (a : Small X) : Small X := ⟨a.m.neg,a.eq,a.enum⟩
def relabel (a : Small X) (f : Y → X) : Small Y := ⟨a.m.relabel f,a.eq,a.enum⟩

def hit (f : X → Bool) : Small X := ⟨DFA.hit f,inferInstanceAs (DecidableEq Bool),DFA.bits⟩

def avoid (f g : X → Bool) : Small X :=
  let e := DFA.bits.prod DFA.bits
  let fs : Enum (Bool × Bool → Bool) := ⟨boolMaps e.list,maps_full _ e.all⟩
  ⟨DFA.avoid f g,by
    letI := decideFunc e
    change DecidableEq (Bool × (Bool × Bool → Bool))
    infer_instance,DFA.bits.prod fs⟩

def singleton (f : X → Bool) := (hit f).combine (avoid f f) (· && ·)

def back (a : Small Y) (wp : X → (Y → Bool) → Bool) (alphabet : List X) : Small X :=
  @DFA.trim X (a.m.back wp) (decideFunc a.enum) alphabet

theorem back_accepts (a : Small Y) (wp : X → (Y → Bool) → Bool) (alphabet xs : List X)
    (over : Over (fun x => x ∈ alphabet) xs) :
    (a.back wp alphabet).m.accepts xs = (a.m.back wp).accepts xs :=
  @DFA.trim_accepts X (a.m.back wp) (decideFunc a.enum) alphabet xs over

def project (a : Small (X × Bool)) (alphabet : List X) : Small X :=
  (a.back (Guess.choose DFA.bits) alphabet).back (fun x f => f x) alphabet

theorem project_accepts (a : Small (X × Bool)) (alphabet xs : List X)
    (over : Over (fun x => x ∈ alphabet) xs) :
    (a.project alphabet).m.accepts xs = (DFA.project a.m).accepts xs := by
  rw [project,back_accepts _ _ _ _ over]
  change (a.back _ _).m.flip.accepts xs = _
  rw [DFA.flip_accepts,back_accepts,DFA.project,DFA.flip_accepts]
  · rfl
  · exact fun x hx => over x (List.mem_reverse.mp hx)

end Small
end EH26.Sweep
