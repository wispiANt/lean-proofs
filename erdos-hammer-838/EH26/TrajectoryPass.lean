module

public import EH26.TrajectoryBoard

/-! One traversal of the EH25 table. A pre-answer vector is equivalent
to the entire contingent tree at the visit, before the branch is known. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree.Board
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni

variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} {a : Render p (ops F) T}
  (d : Board a L) (u : U) (xs : List A) (back : Bool)
  (r : Nat → L) (v : Nat → Tape F)

def codes (i : Nat) := d.label (r i)
def states (i : Nat) := d.state (r i) (v i)

def replay (k : (Nat → C) → (Nat → S) → Prop) :
    (d.round u xs back).Trace F → (Nat → C) → (Nat → S) → Prop
  | [],c,s => k c s
  | t::ts,c,s => replay k ts (put c t.pos (d.letter u xs t.reply))
      (put s t.pos (d.saved u xs t.reply (push (pad t.move) (v t.pos))))

theorem visit (i : Nat) (c : C) (s : S) (g : C × S → Prop)
    (hc : c = d.codes r i) (hs : s = d.states r v i) [Inhabited Z] :
    pre (p.moves.game u) xs (c,s) g ↔
      ∃ z : Vec F (d.round u xs back).width, ∀ b : Out L B xs, b.1 = r i →
        g (d.letter u xs b,d.saved u xs b (push (pad z) (v i))) := by
  subst c; subst s
  rw [pre,Game.play_one]
  constructor
  · rintro ⟨tr,w⟩
    obtain ⟨z,rfl⟩ := d.tree_onto u xs back tr
    refine ⟨z,fun b e => ?_⟩
    obtain ⟨x,b⟩ := b
    dsimp only at e
    subst x
    have h := w (legal p.moves u xs (d.label (r i)) b)
      (allowed p.moves u xs (d.label (r i)) b)
    dsimp only at h
    rw [advance_eq] at h
    exact h
  · rintro ⟨z,w⟩
    refine ⟨tree (a:=a) xs (pad z),fun b ok => ?_⟩
    have h := w (r i,b) rfl
    simp only [letter,saved,path,legal_eq p.moves u xs (d.label (r i)) b ok] at h
    dsimp only
    rw [advance_eq]
    exact h

variable (t : Table A D U)
theorem scan [Inhabited Z] (is : List Nat) (nd : is.Nodup)
    (k : (Nat → C) → (Nat → S) → Prop) (c : Nat → C) (s : Nat → S)
    (hc : ∀ i ∈ is, c i = d.codes r i) (hs : ∀ i ∈ is, s i = d.states r v i) :
    (p.moves.many (expand t)).play (is.flatMap fun i => xs.map fun x => (i,x)) k c s ↔
      (d.round t.1.1 xs back).Traverse r is
        (fun ts => d.replay t.1.1 xs back v k ts c s) := by
  induction is generalizing c s with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,Game.play_append,visit_pre,
      d.visit t.1.1 xs back r v i _ _ _ (hc i (by simp)) (hs i (by simp)),Round.Traverse]
    apply exists_congr
    intro z
    apply forall_congr'
    intro b
    apply forall_congr'
    intro _
    apply ih rest
    · intro j hj
      have ne : j ≠ i := fun e => no (e ▸ hj)
      exact (if_neg ne).trans (hc j (by simp [hj]))
    · intro j hj
      have ne : j ≠ i := fun e => no (e ▸ hj)
      exact (if_neg ne).trans (hs j (by simp [hj]))

end EH26.Trajectory.VisitTree.Board
