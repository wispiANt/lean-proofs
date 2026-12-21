module

public import EH25.SweepProgram

@[expose] public section

/-! Simulate a public strategy at physical positions. Gaps are played
with legal fillers up to the next requested position. -/
namespace EH25.SweepPhysical

structure Visit (P Z B : Type) where
  pos : P
  move : Z
  reply : B

/-- H can store the entire history, including earlier sweeps. An answer
is encoded by the whole enriched record B. -/
structure Field (P H Z A B : Type) where
  propose : H → P → Z
  save : H → P → Z → B → H
  record : P → A
  prior : B → A
  filler : P → B
  legal : ∀ p, prior (filler p) = record p

abbrev Cursor (P H : Type) := List P × H
variable {P H Z A B : Type}
namespace Field
variable (q : Field P H Z A B)

def next (h : H) (p : P) (b : B) := q.save h p (q.propose h p) b

/-- A complete legal play through the given traversal list. -/
inductive Played : H → List P → List (Visit P Z B) → Prop where
  | done (h) : Played h [] []
  | visit {h p ps b vs} : q.prior b = q.record p → Played (q.next h p b) ps vs →
      Played h (p::ps) (⟨p,q.propose h p,b⟩::vs)

theorem fill (h : H) (ps : List P) : ∃ vs, q.Played h ps vs := by
  induction ps generalizing h with
  | nil => exact ⟨[],.done h⟩
  | cons p ps ih =>
    obtain ⟨vs,hv⟩ := ih (q.next h p (q.filler p))
    exact ⟨_,.visit (q.legal p) hv⟩

theorem positions {h : H} {ps : List P} {vs : List (Visit P Z B)}
    (play : q.Played h ps vs) : vs.map Visit.pos = ps := by
  induction play with
  | done => rfl
  | visit _ _ ih => exact congrArg (List.cons _) ih

variable [DecidableEq P]

def seek (target : P) : List P → H → Cursor P H
  | [], h => ([],h)
  | p::ps, h => if p = target then (p::ps,h)
      else seek target ps (q.next h p (q.filler p))

/-- The forecast does not read the new answer. -/
def forecast (u : Cursor P H) (p : P) : Z := q.propose (q.seek p u.1 u.2).2 p

def commit (u : Cursor P H) (p : P) (b : B) : Cursor P H :=
  let pre := q.seek p u.1 u.2
  (pre.1.tail,q.next pre.2 p b)

/-- Seeking the first available occurrence preserves every subsequent
requested position, and prepends the forecast move to the visible play. -/
theorem insert (h : H) (ps : List P) (p : P) (b : B) (rest : List P)
    (sub : (p::rest).Sublist ps) (legal : q.prior b = q.record p) :
    let u := q.commit (ps,h) p b
    rest.Sublist u.1 ∧ ∀ vs, q.Played u.2 u.1 vs →
      ∃ ws, q.Played h ps ws ∧ (⟨p,q.forecast (ps,h) p,b⟩::vs).Sublist ws := by
  induction ps generalizing h with
  | nil => simp at sub
  | cons x xs ih =>
    by_cases e : x = p
    · subst x
      simp only [commit,forecast,seek,ite_true,List.tail_cons]
      exact ⟨List.cons_sublist_cons.mp sub,fun _ hv =>
        ⟨_,.visit legal hv,List.Sublist.refl _⟩⟩
    · have tail : (p::rest).Sublist xs :=
        (List.sublist_cons_iff.mp sub).resolve_right (fun ⟨_,eq,_⟩ => e (List.cons.inj eq).1.symm)
      have k := ih (q.next h x (q.filler x)) tail
      simp only [commit,forecast,seek,ite_eq_right e] at k ⊢
      refine ⟨k.1,?_⟩
      intro vs play
      obtain ⟨ws,run,seen⟩ := k.2 vs play
      exact ⟨_,.visit (q.legal x) run,seen.cons _⟩

end Field
end EH25.SweepPhysical
