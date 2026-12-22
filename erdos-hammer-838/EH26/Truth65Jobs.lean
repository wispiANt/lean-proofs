module

public import EH26.Truth65

/-! Multiple passes can have unrelated guard types, scalar blocks,
and packet generators. The finite output lives in the same Cert64 type. -/

@[expose] public section
namespace EH26.Frame.Truth65
open Cert64 Search57 Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni
variable {a n : Nat} (e : Env R) (c : Fin n → Fin a)

structure Job (a : Nat) where
  B : Type
  oracle : Oracle (Fin a) B
  program : Search57.Program B

def batchAll : List (Job a) → Nat → Batch
  | [], _ => ⟨[],[]⟩
  | p::ps, i =>
    let u := compile p.oracle p.program i
    let v := batchAll ps (i+u.width)
    ⟨u.query :: v.queries,u.truth ++ v.truth⟩

theorem batch_iff (ps : List (Job a)) (i : Nat) (pre : Truth)
    (h : Before pre i) (ρ : Nat → Fin n) :
    run (Sweep.finite a) (view a (pre ++ (batchAll ps i).truth)) e c
      ((batchAll ps i).queries.foldr Query.both (.literal true)).program ρ ↔
    ∀ p ∈ ps, run (Sweep.finite a) p.oracle e c p.program ρ := by
  induction ps generalizing i pre with
  | nil => exact ⟨fun _ p m => by contradiction,fun _ => rfl⟩
  | cons p ps ih =>
    have left := run_iff p.oracle e c p.program i pre (batchAll ps (i+(compile p.oracle p.program i).width)).truth h ρ
    have right := ih _ _ (h.append (bound p.oracle p.program i) (Nat.le_add_right ..))
    simp only [batchAll,List.foldr_cons,List.append_assoc,List.forall_mem_cons] at left right ⊢
    exact and_congr left right

section
variable (b : Base) (ts : List Step) (endTests : Cert50.Tests)
  (ps : List (Job b.alphabet))

def assemble : Cert :=
  let z := batchAll ps 0
  ⟨ts,endTests,b,z.queries,z.truth⟩

theorem assembled_iff (m : b.pattern.Data) :
    (assemble b ts endTests ps).description.Accepts m ↔
    b.pattern.Valid m ∧ ∀ p ∈ ps, ∀ n, 0 < n → ∀ c : Nat → Fin b.alphabet, ∀ i : Fin n,
      run (Sweep.finite b.alphabet) p.oracle (R.Enum.envM m) (color c) p.program (fun _ => i) := by
  have ok (n : Nat) (c : Nat → Fin b.alphabet) (i : Fin n) :=
    batch_iff (R.Enum.envM m) (color c) ps 0 [] (fun _ z => by contradiction) (fun _ => i)
  simp only [List.nil_append] at ok
  constructor
  · intro h
    exact ⟨h.1,fun p hp n hn c i => (ok n c i).mp (h.2 n hn c i) p hp⟩
  rintro ⟨v,h⟩
  exact ⟨v,fun n hn c i => (ok n c i).mpr fun p hp => h p hp n hn c i⟩

end
end EH26.Frame.Truth65
