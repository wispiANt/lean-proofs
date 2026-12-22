module

public import EH26.Recipe52
public import EH26.Word53Base

/-! The initial-cell packet and the other common W parameters
occupy one prefix. Test equality on all pairs of ranks in the selection.
Keep a nontrivial natural group through minimization and the option extension. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Sweep53
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

def shared (n : Nat) : Word53.Source B :=
  .neg (.block 1 (.neg (.atom () [1,0] (.pure
    (Sentence.all (List.range n) (fun k => .equal (.var 0 0 k) (.var 0 1 k)))))))

def agrees (n : Nat) (v : Index → Tape F) (xs : List Index) :=
  ∀ i j : Fin xs.length, ∀ k < n, v (xs.get i) 0 k = v (xs.get j) 0 k

theorem shared_iff (n : Nat) (c : Index → B) (v : Index → Tape F)
    (a : Entries (Group F)) (xs : List Index) :
    Word53.holds (shared n) c v a xs ↔ agrees n v xs := by
  simp only [Word53.holds,shared,Valued.Indexed.Source.holds,
    Valued.Indexed.world,Valued.Indexed.stack,Word53.data,Valued.eval,
    Valued.Formula.holds,Sentence.all_iff,Sentence.holds,Term.eval,
    List.mem_range,List.map_cons,List.map_nil,not_exists,Classical.not_not]
  constructor
  · intro h i j
    exact h i (fun _ => j)
  · intro h i ρ
    exact h i (ρ 0)

theorem nz_map {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
    [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
    (f : Map F K) (nz : Nonzero (Group F)) : Nonzero (Group K) := by
  obtain ⟨x,h⟩ := nz
  have p := ((embedded f).lt 0 x).mp h
  rw [(embedded f).zero] at p
  exact ⟨_,p⟩

variable [DecidableEq B]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)

theorem laws (nz : Nonzero (Group F)) :
    Valued.Laws (Natural.value (w.U.Power P.N.F)) := by
  obtain ⟨j,_⟩ := Review49.Placed.source P
  exact Valued.natural w.ivK (nz_map (diagonal w.U) (nz_map j nz))

open Profile50 in
def fixedCodes := common D w.samples.positions (addresses D) ++ store D true

open Profile50 in
theorem fixedEntry (i j : Index) (x : Code) (m : x ∈ fixedCodes w) :
    entry D i x = entry D j x := by
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
        rfl
      obtain ⟨_,_,t⟩ := List.mem_flatMap.mp m
      rcases List.mem_append.mp t with t|t <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp t <;> rfl
    obtain ⟨_,_,t⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
    rfl
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp t with t|t <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp t <;> rfl

open Profile50 in
theorem shared_lifted (i j : Index) (k : Nat) (m : k < (fixedCodes w).length) :
    w.lifted i 0 k = w.lifted j 0 k := by
  have e : codes D w.samples.positions = fixedCodes w ++ store D false := rfl
  simp only [Witnesses.lifted,Function.comp_apply,copyTape,tape,word,push,
    List.getElem?_map,e,List.getElem?_append_left m,List.getElem?_eq_getElem m,
    Option.map_some,Option.getD_some]
  exact congrArg (diagonal w.U).map (fixedEntry w _ _ _ (List.getElem_mem m))

end EH26.Frame.Sweep53
