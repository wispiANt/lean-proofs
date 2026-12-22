module

public import EH26.Align69
public import EH26.Pivot69Match
public import EH26.Seed69Tuple

/-! A single real matrix witnesses the scalar and word requirements of all
passes. Each local batch keeps its original alphabet and guard types. -/

@[expose] public section
namespace EH26.Frame.Batch69
open Cert50 Cert64 Sweep.Scalar Test69
structure Part (a : Nat) where
  clauses : List Sentence
  jobs : List (Truth65.Job a)

variable (b : Base) (ts : List Step) (T : Tests) (x : b.pattern.Data)

def batch (ps : List (Part b.alphabet)) :=
  Truth65.assemble (attach b (ps.flatMap Part.clauses)) ts T (ps.flatMap Part.jobs)

theorem project {ps : List (Part b.alphabet)}
    (acc : (batch b ts T ps).description.Accepts x)
    (qs : List (Part b.alphabet)) (sub : qs ⊆ ps) (us : List Step) (V : Tests) :
    (batch b us V qs).description.Accepts x := by
  obtain ⟨valid,run⟩ := (Truth65.assembled_iff (attach b _) ts T _ x).mp acc
  obtain ⟨base,holds⟩ := Test69.checked b _ x valid
  apply (Truth65.assembled_iff _ _ _ _ _).mpr
  constructor
  · refine ⟨?_,base.2⟩
    change (Sentence.both b.scalar (.all (qs.flatMap Part.clauses) id)).holds _ _
    rw [Sentence.holds,Sentence.all_iff]
    refine ⟨base.1,?_⟩
    intro f hf
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hf
    exact holds f (List.mem_flatMap.mpr ⟨p,sub hp,m⟩)
  · intro j hj
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hj
    exact run j (List.mem_flatMap.mpr ⟨p,sub hp,m⟩)

theorem one {ps : List (Part b.alphabet)} (acc : (batch b ts T ps).description.Accepts x)
    (p : Part b.alphabet) (mem : p ∈ ps) (us : List Step) (V : Tests) :
    (Truth65.assemble (attach b p.clauses) us V p.jobs).description.Accepts x := by
  have h := project b ts T x acc [p] (by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact mem) us V
  unfold batch at h
  have e : [p].flatMap Part.clauses = p.clauses := by simp
  have f : [p].flatMap Part.jobs = p.jobs := by simp
  let A := fun (cs : List Sentence) (js : List (Truth65.Job b.alphabet)) =>
    (Truth65.assemble (attach b cs) us V js).description.Accepts x
  change A ([p].flatMap Part.clauses) ([p].flatMap Part.jobs) at h
  rw [e,f] at h
  exact h

end EH26.Frame.Batch69
