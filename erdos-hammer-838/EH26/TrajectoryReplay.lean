module

public import EH26.TrajectoryPass

/-! Replay the entire visit at each position. Only positions in the
actual game matter even if a record has arbitrary filler values elsewhere. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni

namespace Round
variable {L K F : Type} (l : Round L K) (r : Nat → L)
theorem traverse (pol : l.Policy F) (h : l.Trace F) (is : List Nat)
    (k : l.Trace F → Prop) (win : ∀ ts, (l.field r pol).Played h is ts → k ts) :
    l.Traverse r is k := by
  induction is generalizing h k with
  | nil => exact win _ (.done _)
  | cons i is ih =>
    exact ⟨pol.propose h i,fun b legal =>
      ih ((l.field r pol).next h i b) _ (fun _ play => win _ (.visit legal play))⟩
end Round

namespace VisitTree
variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} {a : Render p (ops F) T}

def Stable (is : List Nat) (k : (Nat → C) → (Nat → S) → Prop) :=
  ∀ (c c' : Nat → C) (s s' : Nat → S), (∀ i ∈ is, c i = c' i) →
    (∀ i ∈ is, s i = s' i) → (k c s ↔ k c' s')

namespace Board
variable (d : Board a L) (u : U) (xs : List A) (back : Bool)
    (r : Nat → L) (v : Nat → Tape F)

theorem replay_eq (k : (Nat → C) → (Nat → S) → Prop)
    (ts : (d.round u xs back).Trace F) (nd : (ts.map EH25.SweepPhysical.Visit.pos).Nodup)
    (c : Nat → C) (s : Nat → S) :
    d.replay u xs back v k ts c s ↔
    ∃ c' s', k c' s' ∧
      (∀ i, i ∉ ts.map EH25.SweepPhysical.Visit.pos → c' i = c i ∧ s' i = s i) ∧
      (∀ t ∈ ts,
        c' t.pos = d.letter u xs t.reply ∧
        s' t.pos = d.saved u xs t.reply (push (pad t.move) (v t.pos))) := by
  -- This statement is used on traces with distinct visits.
  induction ts generalizing c s with
  | nil =>
    constructor
    · exact fun h => ⟨_,_,h,fun _ _ => ⟨rfl,rfl⟩,by simp⟩
    · rintro ⟨c',s',w,h,_⟩
      rwa [← funext (fun i => (h i (by simp)).1),← funext (fun i => (h i (by simp)).2)]
  | cons x ts ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    rw [replay,ih nd]
    constructor
    · rintro ⟨c',s',w,z,t⟩
      refine ⟨_,_,w,?_,?_⟩
      · intro i no
        simp only [List.map_cons,List.mem_cons,not_or] at no
        simpa [put,no.1] using z i no.2
      intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · simpa [put] using z y.pos notin
      exact t _ m
    · rintro ⟨c',s',w,z,t⟩
      refine ⟨_,_,w,?_,fun y m => t _ (List.mem_cons_of_mem _ m)⟩
      intro i no
      by_cases e : i = x.pos
      · subst i
        simpa [put] using t x (by simp)
      simpa [put,e] using z i (by simp [no,e])

theorem realized (is : List Nat) (nd : is.Nodup)
    (k : (Nat → C) → (Nat → S) → Prop) (stable : Stable is k)
    (pol : (d.round u xs back).Policy F) (ts : (d.round u xs back).Trace F)
    (run : ((d.round u xs back).field r pol).Played pol.start is ts) :
    let l := d.round u xs back
    let q := d.after u xs back
    d.replay u xs back v k ts (d.codes r) (d.states r v) ↔
      k (q.codes (l.records ts)) (q.states (l.records ts) (l.update v ts)) := by
  intro l q
  have pos := (l.field r pol).positions run
  have nd' : (ts.map EH25.SweepPhysical.Visit.pos).Nodup := by rw [pos]; exact nd
  rw [d.replay_eq _ _ _ _ _ _ nd']
  constructor
  · rintro ⟨c',s',w,_,seen⟩
    exact (stable _ _ _ _ (fun i hi => (seen _ (l.at_position r run nd i hi)).1)
      (fun i hi => (seen _ (l.at_position r run nd i hi)).2)).mp w
  · intro w
    let c' i := if i ∈ is then q.codes (l.records ts) i else d.codes r i
    let s' i := if i ∈ is then q.states (l.records ts) (l.update v ts) i else d.states r v i
    refine ⟨c',s',(stable c' _ s' _ (fun i hi => if_pos hi) (fun i hi => if_pos hi)).mpr w,?_,?_⟩
    · intro i no
      rw [pos] at no
      exact ⟨if_neg no,if_neg no⟩
    · intro t m
      have h : t.pos ∈ is := pos ▸ List.mem_map.mpr ⟨t,m,rfl⟩
      simp only [c',s',if_pos h,codes,states,Round.update,l.record_at ts nd' t m,l.moves_at ts nd' t m]
      exact ⟨rfl,rfl⟩

end Board
end VisitTree
end EH26.Trajectory
