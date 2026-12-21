module

public import BM.Finite

@[expose] public section

namespace BM

/-- A finite obstruction gives a computable forcing length for every n. -/
def Input.forcingBound (a : Input) (m n : Nat) := bound Predicate.arity a.family m n

theorem Input.forcingBound_correct (a : Input) (m : Nat) (h : a.check m = false) (n : Nat) :
    Forces Predicate.arity Predicate.holds a.family n (a.forcingBound m n) :=
  force_of_block _ _ (fun w => by have := (a.correct m).mpr w; simp_all) n

def Input.search (a : Input) (fuel : Nat) :=
  (List.range (fuel+1)).find? (fun m => !a.check m)

theorem Input.search_sound (a : Input) (fuel m : Nat) (h : a.search fuel = some m) :
    a.isES ∧ ∀ n, Forces Predicate.arity Predicate.holds a.family n (a.forcingBound m n) := by
  have q : a.check m = false := by
    simpa using List.find?_some h
  exact ⟨a.es_iff_rejection.mpr ⟨m,q⟩,a.forcingBound_correct m q⟩

theorem Input.search_complete (a : Input) :
    a.isES ↔ ∃ fuel m, a.search fuel = some m := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := a.es_iff_rejection.mp h
    refine ⟨m,?_⟩
    cases e : a.search m with
    | some k => exact ⟨_,rfl⟩
    | none =>
      have z := List.find?_eq_none.mp e m (List.mem_range.mpr (Nat.lt_succ_self _))
      simp [hm] at z
  · rintro ⟨fuel,m,h⟩
    exact (a.search_sound fuel m h).1
end BM
