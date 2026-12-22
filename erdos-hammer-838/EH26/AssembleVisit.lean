module

public import EH26.TrajectoryPolicy

/-! Connect a frame game, whose stack is in reverse order and whose
indices count visits, to the actual pass in physical position order. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.Round
open EH25.SweepOnline EH26.Sweep.Scalar
variable {A B F : Type} (l : Round A B) [Lean.Grind.Field F]

abbrev Stack (F : Type) := List (Erdos838.Sweep.Visit (Vec F l.width) B)

def placed (ps : List Nat) (h : l.Stack F) : l.Trace F :=
  h.reverse.map fun t => ⟨ps[t.i]?.getD 0,t.z,t.b⟩

omit [Lean.Grind.Field F] in
theorem placed_cons (ps : List Nat) (h : l.Stack F) (i : Nat) (z : Vec F l.width) (b : B)
    (m : ps[h.length]? = some i) :
    l.placed ps (⟨h.length,z,b⟩::h) = l.placed ps h ++ [⟨i,z,b⟩] := by
  simp [placed,m]

variable (r : Nat → A)

omit [Lean.Grind.Field F] in
theorem of_stack (ps : List Nat) (goal : l.Trace F → Prop)
    (legal : Nat → B → Prop) (finish : l.Stack F → Prop)
    (cover : ∀ i : Nat, ∀ a, ps[i]? = some a → ∀ b, l.prior b = r a → legal i b)
    (done : ∀ h : l.Stack F, h.length = ps.length → finish h → goal (l.placed ps h))
    (is : List Nat) (h : l.Stack F)
    (suf : (l.placed ps h).map EH25.SweepPhysical.Visit.pos ++ is = ps)
    (win : Erdos838.Sweep.Wins legal finish is.length h) :
    l.Traverse r is (fun ts => goal (l.placed ps h ++ ts)) := by
  induction is generalizing h with
  | nil =>
    cases win with
    | done k =>
      rw [Traverse,List.append_nil]
      apply done _ _ k
      simpa [placed] using congrArg List.length suf
  | cons i is ih =>
    have m : ps[h.length]? = some i := by
      rw [← suf,List.getElem?_append_right (by simp [placed])]
      simp [placed]
    rw [Traverse]
    cases win with
    | play z k =>
      refine ⟨z,fun b hb => ?_⟩
      have next := k b (cover _ _ m _ hb)
      have e := l.placed_cons ps h i z b m
      have ord : (l.placed ps (⟨h.length,z,b⟩::h)).map EH25.SweepPhysical.Visit.pos ++ is = ps := by
        simp only [e,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
        exact suf
      simpa only [e,List.append_assoc,List.singleton_append] using ih _ ord next

theorem of_visits (ps : List Nat) (v : Nat → Tape F) (g : Goal B F)
    (legal : Nat → B → Prop) (finish : l.Stack F → Prop)
    (cover : ∀ i : Nat, ∀ a, (orient l.back ps)[i]? = some a → ∀ b, l.prior b = r a → legal i b)
    (done : ∀ h : l.Stack F, h.length = ps.length → finish h →
      let ts := l.placed (orient l.back ps) h
      g (l.records ts) (l.update v ts))
    (win : Erdos838.Sweep.Wins legal finish ps.length []) :
    l.predecessor ps g r v := by
  have len : (orient l.back ps).length = ps.length := by cases l.back <;> simp [orient]
  let goal := fun ts => g (l.records ts) (l.update v ts)
  have k := l.of_stack r (orient l.back ps) goal legal finish cover
    (fun h e => done h (e.trans len)) (orient l.back ps) [] rfl (by rwa [len])
  exact l.policy r _ goal k

end EH26.Trajectory.Round
