module

public import EH26.Word53Base

/-! Normalize arbitrary repeated lookups in the scalar compiler to
ordered subwords of bounded size. Pairing interleaves tape depths. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Word53
open Std Lean.Grind Linear Natural Trajectory Cert50 Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Valued.Indexed hiding Index Source
open scoped Classical
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

variable {n : Nat}

theorem lookup {α : Type} [DecidableEq α] {x : α} {xs : List α} (m : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    by_cases h : y = x
    · subst y; simp
    have t := (List.mem_cons.mp m).resolve_left (Ne.symm h)
    simpa [List.idxOf_cons,show (y == x) = false by simpa using h] using ih t

def cover (is : List (Fin n)) :=
  ((parts (List.finRange n)).filter fun js =>
    decide (js.length ≤ is.length) && is.all (fun i => js.contains i)).headD []

theorem listed (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange]

theorem cover_ok (is : List (Fin n)) :
    cover is ∈ parts (List.finRange n) ∧ (cover is).length ≤ is.length ∧ is ⊆ cover is := by
  have ex : ∃ js, js.Sublist (List.finRange n) ∧ js.length ≤ is.length ∧ is ⊆ js := by
    induction is with
    | nil => exact ⟨[],List.nil_sublist _,by simp,by simp⟩
    | cons i is ih =>
      obtain ⟨js,h,b,m⟩ := ih
      obtain ⟨ks,k,a,c,d⟩ := Word46.merge (List.singleton_sublist.mpr (listed i)) h
      exact ⟨ks,k,by simp at d ⊢;omega,List.cons_subset.mpr
        ⟨a.subset (.head _),List.Subset.trans m c.subset⟩⟩
  let l := (parts (List.finRange n)).filter fun js =>
    decide (js.length ≤ is.length) && is.all (fun i => js.contains i)
  have e (js) : js ∈ l ↔ js ∈ parts (List.finRange n) ∧ js.length ≤ is.length ∧ is ⊆ js := by
    simp [l,List.subset_def]
  obtain ⟨js,h,m⟩ := ex
  have t := (e js).mpr ⟨parts_mem.mpr h,m⟩
  apply (e _).mp
  change l.headD [] ∈ l
  revert t
  cases l <;> intro t
  case nil => contradiction
  case cons => exact .head _

def arities (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range n).flatMap fun i => (arities n m).map (i :: ·)

theorem arities_mem (is : List Nat) (h : ∀ i ∈ is, i < n) : is ∈ arities n is.length := by
  induction is with
  | nil => exact .head _
  | cons i is ih => exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (h _ (.head _)),
      List.mem_map.mpr ⟨is,ih (fun _ m => h _ (.tail _ m)),rfl⟩⟩

def project : Indexed.Key Unit → List Nat → Env Term
  | .base _,is => fun d i j => match is[i]? with
    | some a => .var d a j
    | none => .int 0
  | .pair k l r,is => Indexed.zip (project l (is.take k)) (project r (is.drop k))

def testsFor (a : Indexed.Key Unit) (m : Nat) (t : Code) : Tests :=
  (List.range (m+1)).flatMap fun n => (arities n m).flatMap fun is =>
    t.observations.map fun p => (n,Subst.term (project a is) p)

def gather : Indexed.Index Unit (List C → Prop) Code → Tests
  | .literal _ | .guard _ _ => []
  | .atom a is t => testsFor a is.length t
  | .neg p | .block _ p => gather p
  | .both p q => gather p ++ gather q

def lower (p : Source C) := gather (p.compile ())

def specialize (a : Indexed.Key Unit) (is : List (Fin n)) (p : Term) :=
  Subst.term (project a (is.map (cover is).idxOf)) p

theorem specialize_mem (a : Indexed.Key Unit) (is : List (Fin n)) {t : Code} {p : Term}
    (h : p ∈ t.observations) :
    ((cover is).length,specialize a is p) ∈ testsFor a is.length t := by
  obtain ⟨_,b,s⟩ := cover_ok is
  have m : is.map (cover is).idxOf ∈ arities (cover is).length is.length := by
    have k := arities_mem (n:=(cover is).length) (is.map (cover is).idxOf) (by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact List.idxOf_lt_length_of_mem (s hx))
    simpa using k
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le b),
    List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,h,rfl⟩⟩⟩

variable (xs : List Index) (v : Index → Tape F) (b : Entries (Group F))

theorem projected (a : Indexed.Key Unit) (is js : List (Fin xs.length)) (sub : is ⊆ js) :
    Subst.Realizes (project a (is.map js.idxOf)) (read ((js.map xs.get).map v))
      (world (data xs v b) a is).1 := by
  induction a generalizing is with
  | base =>
    intro d i j
    simp only [project,world,data,Trajectory.read,List.getElem?_map]
    cases z : is[i]? with
    | none => exact Subst.zero
    | some x =>
      have e := lookup (sub (List.mem_of_getElem? z))
      simp only [Option.map_some,Term.eval,Trajectory.read,List.getElem?_map]
      rw [e]; rfl
  | pair k l r ih jh =>
    intro d i j
    simp only [project,world,Indexed.zip,← List.map_take,← List.map_drop]
    split
    · exact ih _ (List.Subset.trans (List.take_sublist ..).subset sub) _ _ _
    · exact jh _ (List.Subset.trans (List.drop_sublist ..).subset sub) _ _ _

theorem specialize_ok (a : Indexed.Key Unit) (is : List (Fin xs.length)) (p : Term) :
    (specialize a is p).eval (ops F) (read (((cover is).map xs.get).map v)) =
      p.eval (ops F) (world (data xs v b) a is).1 :=
  Subst.eval (projected xs v b a is _ (cover_ok is).2.2) p

end EH26.Frame.Word53
