module

public import EH25.SweepStage

/-! Carry both physical consistency and all prior test agreements
through the actual output of one strategy traversal. -/

@[expose] public section
namespace EH25.SweepPhysical.Stage
open SweepOnline
variable {P A Y : Type} [DecidableEq P] (l : Stage P A)

theorem next_ready (i : Input Y P A) (r : P → A) (pol : l.Policy)
    (ps : List P) (vs : l.Trace) (cs : List (List (l.Out Y)))
    (nd : ps.Nodup) (play : (l.field r pol).Played pol.start (orient l.back ps) vs)
    (all : Complete Prod.snd cs)
    (sub : ((((orient l.back cs).flatten).map ((l.field r pol).observe i)).map
      (Field.strip i)).Sublist vs) :
    (l.nextInput i r pol).Ready (l.records vs) ps cs := by
  have eq := (l.field r pol).positions play
  have nd' : (vs.map Visit.pos).Nodup := by
    rw [eq]
    cases l.back
    · exact nd
    exact List.pairwise_reverse.mpr (nd.imp (fun h => Ne.symm h))
  refine ⟨all,?_,?_⟩
  · intro es pick
    have s := (((pick.orient_picks l.back).flatten.map
      ((l.field r pol).observe i)).map (Field.strip i)).trans sub
    have p := s.map Visit.pos
    rw [eq,List.map_map,List.map_map,orient_map,orient_iff] at p
    exact p
  · intro b hb x hx
    have mb : b ∈ orient l.back cs := by cases l.back <;> simpa [orient] using hb
    have mx := List.mem_flatten.mpr ⟨b,mb,hx⟩
    have m := sub.subset (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨x,mx,rfl⟩,rfl⟩)
    exact (l.records_at vs nd' _ m).symm

/-- The supplied move strategy may depend on all earlier stages. Every
position is played, even if no retained block includes it. -/
theorem propagate (i : Input Y P A) (r : P → A) (pol : l.Policy) (t : l.Tests Y)
    (arity : ∀ j, (t.later j).length ≤ l.d)
    (ps : List P) (bs : List (List Y)) (old : List Y → Prop) (n : Nat)
    (nd : ps.Nodup) (ready : i.Ready r ps bs) (inv : Invariant i.label old bs)
    (long : l.level.quota n ≤ bs.length) :
    ∃ (vs : l.Trace) (cs : List (List (l.Out Y))),
      (l.field r pol).Played pol.start (orient l.back ps) vs ∧ cs.length = n ∧
      (l.nextInput i r pol).Ready (l.records vs) ps cs ∧
      Invariant Prod.snd (l.retained i r pol t old vs) cs := by
  let q := l.field r pol
  let g := q.sim i (q.report i t)
  obtain ⟨ts,cs,h⟩ := l.level.advance i.fallback i.label old g
    (orient l.back ps,pol.start) bs n inv long
  obtain ⟨vs,play,visible⟩ := q.physical i (ready.orient_ready l.back) h.played
  have sub := (q.projections i (zs := (orient l.back cs).flatten) h.retained).trans visible
  refine ⟨vs,cs,play,h.length,l.next_ready i r pol ps vs cs nd play h.invariant.complete sub,
    h.invariant.complete,?_⟩
  intro es pick
  obtain ⟨parents,prior,uniform⟩ := h.invariant.holds es pick
  exact ⟨prior,q.coherent i t arity uniform,
    (((pick.orient_picks l.back).flatten.map (q.observe i)).map (Field.strip i)).trans sub,
    fun x hx => (parents x hx).2⟩

end EH25.SweepPhysical.Stage
