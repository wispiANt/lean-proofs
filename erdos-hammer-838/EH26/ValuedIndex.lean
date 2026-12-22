module

public import EH26.ValuedWorld

/-! Index formulas with finite blocks of individual index quantifiers.
Ordinary tests may include color, order and equality. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
variable {A B I L : Type}

inductive Index (A B L : Type) where
  | literal (b : Bool)
  | guard (b : B) (args : List Nat)
  | atom (a : Key A) (args : List Nat) (p : L)
  | neg (p : Index A B L)
  | both (p q : Index A B L)
  | block (n : Nat) (p : Index A B L)

def stack (n : Nat) (x y : Nat → I) (i : Nat) := if i < n then x i else y (i-n)

abbrev Reader (A I L : Type) := Key A → List I → L → Prop

def Index.holds (g : B → List I → Prop) (r : Reader A I L) (ρ : Nat → I) :
    Index A B L → Prop
  | .literal b => b = true
  | .guard b args => g b (args.map ρ)
  | .atom a args p => r a (args.map ρ) p
  | .neg p => ¬ p.holds g r ρ
  | .both p q => p.holds g r ρ ∧ q.holds g r ρ
  | .block n p => ∃ x, p.holds g r (stack n x ρ)

def Index.any {T : Type} (ts : List T) (f : T → Index A B L) : Index A B L :=
  ts.foldr (fun t p => .neg (.both (.neg (f t)) (.neg p))) (.literal false)

variable (g : B → List I → Prop) (r : Reader A I L) (ρ : Nat → I)

theorem Index.any_iff {T : Type} (ts : List T) (f : T → Index A B L) :
    (any ts f).holds g r ρ ↔ ∃ t ∈ ts, (f t).holds g r ρ := by
  induction ts with
  | nil => simp [any,holds]
  | cons t ts ih =>
    change (neg (both (neg (f t)) (neg (any ts f)))).holds g r ρ ↔ _
    simp only [holds,ih]
    grind

abbrev Body (A B : Type) := Index A B Formula

structure Name (A : Type) where
  key : Key A
  arity : Nat
  body : Formula

def names (k : Kind) : Body A B → List (Name A)
  | .literal _ | .guard _ _ => []
  | .atom a args p =>
    (List.range (count k p + 1)).map fun i => ⟨a,args.length,segment k p i⟩
  | .neg p | .block _ p => names k p
  | .both p q => names k p ++ names k q

def full (a : A) : Name A := ⟨.base a,0,.pure (.truth true)⟩

def args (n : Nat) (x : Nat → I) := (List.range n).map x

def reader (v : Valuation F G) (w : World A I F G) : Reader A I Formula :=
  fun a xs => eval v (w a xs)

def Name.atIndex (v : Valuation F G) (w : World A I F G) (k : Kind)
    (s : Name A) (x : Nat → I) :=
  onLine v (w s.key (args s.arity x)) k s.body

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem full_eq (v : Valuation F G) (w : World A I F G) (k : Kind) (a : A) (x : Nat → I) :
    Name.atIndex v w k (full a) x = fun _ => True :=
  funext fun _ => propext (iff_of_true rfl trivial)

theorem up (v : Valuation F G) (w : World A I F G) (k : Kind) (p : Body A B) :
    ∀ s ∈ names k p, ∀ x : Nat → I, Edge.Up (Name.atIndex v w k s x) := by
  induction p with
  | literal | guard => simp [names]
  | atom a is t =>
    intro s m x
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [Name.atIndex,segment_eq]
    exact Edge.up _ _
  | neg _ ih | block _ _ ih => exact ih
  | both _ _ ih jh =>
    intro s m x
    exact (List.mem_append.mp m).elim (fun h => ih _ h _) (fun h => jh _ h _)

theorem stack_args (n : Nat) (x : Nat → I) :
    (List.range n).map (stack n x ρ) = args n x := by
  exact List.map_congr_left fun _ m => if_pos (List.mem_range.mp m)

theorem realizes (xs : List I) (x : Nat → I) :
    ∃ z : Nat → I, args xs.length z = xs := by
  refine ⟨fun i => xs[i]?.getD (x 0),?_⟩
  apply List.ext_getElem
  · simp [args]
  · intro i h j
    simp [args,List.getElem?_eq_getElem j]

theorem finite (alphabet : List I) (all : ∀ i, i ∈ alphabet) (n : Nat) :
    ∃ l : List (Nat → I), ∀ x : Nat → I, ∃ y ∈ l, args n x = args n y := by
  induction n with
  | zero =>
    exact ⟨alphabet.map (fun i _ => i),fun x => ⟨_,List.mem_map.mpr ⟨x 0,all _,rfl⟩,rfl⟩⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨alphabet.flatMap (fun a => l.map (cons a)),?_⟩
    intro x
    obtain ⟨y,m,k⟩ := h (fun i => x (i+1))
    refine ⟨cons (x 0) y,List.mem_flatMap.mpr ⟨x 0,all _,List.mem_map.mpr ⟨y,m,rfl⟩⟩,?_⟩
    simp only [args,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,cons]
    exact congrArg (List.cons (x 0)) k

end Indexed
end EH26.Valued
