module

public import EH26.Marks68
public import EH26.Slots68
public import EH26.Start66

/-! Finite check for sign agreement with a generated preceding chain.
Include the support of fixed rows so even stray keys are checked. -/

@[expose] public section
namespace EH26.Frame.Marks68
open Std Trajectory Cert50 Linear Lead52 Chain65
open Cert64 (Chain Step)
open Sweep.Scalar.Field (Sign)
variable {a n : Nat} {X B M : Type}

/-- The zero-input case reads each polynomial as an integer. -/
def previous : {Y : Type} → Chain Y → List Y → List Sign
  | _, .start T, xs => Start66.signs T xs.length
  | _, .answer _ _ c, xs => (c.recipe.table xs).map Prod.fst
  | _, .fixed _ _ _ _ r _, xs => (r.table xs).map Prod.fst

def extra (p : Step) : List Nat :=
  match p.body with
  | .inl _ => []
  | .inr d => d.rows.map fun z => z.1.length

def support : {Y : Type} → Chain Y → List Nat
  | _, .start T => T.map Prod.fst
  | _, .answer _ _ c => c.priorTests.map Prod.fst
  | _, .fixed _ p _ _ _ T => T.map Prod.fst ++ extra p

theorem absent (T : Tests) (i : Nat) (no : i ∉ T.map Prod.fst) :
    termsAt T i = [] := by
  have e : T.filter (fun z => z.1 == i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp eq
    exact no (List.mem_map.mpr ⟨p,hp,eq_of_beq eq⟩)
  rw [termsAt,e,List.map_nil]

theorem bounded (s : Schedule X) (ps : List Step) (T : Tests) (xs : List X)
    (no : xs.length ∉ support (build s ps T)) : previous (build s ps T) xs = [] := by
  cases s with
  | start =>
    change (termsAt T xs.length).map _ = []
    rw [absent T _ no,List.map_nil]
  | play s l =>
    simp only [build] at no ⊢
    split at no
    · rename_i ans eq
      simp only [previous]
      change (List.map _ (List.map _ (termsAt T xs.length))) = []
      rw [absent T _ no,List.map_nil,List.map_nil]
    · rename_i d eq
      have missing : xs.length ∉ d.rows.map (fun z => z.1.length) := by
        simp only [support,extra,eq,List.mem_append,_root_.not_or] at no
        exact no.2
      have none : d.rows.find? (fun z => z.1 == xs.map (Cert64.ordinal l)) = none := by
        apply List.find?_eq_none.mpr
        intro z hz test
        have k : z.1 = xs.map (Cert64.ordinal l) := eq_of_beq test
        exact missing (List.mem_map.mpr ⟨z,hz,by simp [k]⟩)
      simp [previous,Cert64.Fixed.recipe,Cert64.readAt,none]

variable [DecidableEq B] (C : Syntax60.Cert X B) (u : Truth67.Menu B a) (q : Chain X)

def checkTable (l : Round X B) (tests : Tests) : Bool :=
  (tests.map Prod.fst ++ support q).all fun i =>
    (patterns l.new i).all fun cs =>
      previous q (cs.map l.prior) == (observations u tests cs).map Prod.fst

def check : Bool := checkTable u q C.l C.tests

variable {s : Schedule X} {ps : List Step} {T : Tests}

theorem tuple_signs (made : q = build s ps T) (ok : check C u q = true) (cs : List B) :
    previous q (cs.map C.l.prior) = (observations u C.tests cs).map Prod.fst := by
  by_cases mem : cs.length ∈ C.tests.map Prod.fst ++ support q
  · exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) cs
      (Lead52.listed cs C.l.new C.l.allB))
  simp only [List.mem_append,_root_.not_or] at mem
  rw [made,observations,absent _ _ mem.1,List.map_nil,List.map_nil]
  exact bounded s ps T _ (by rw [List.length_map,← made]; exact mem.2)

variable [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
  [Lean.Grind.OrderedAdd M] {U : Ultra Trials} {hn : 0 < n} {div : Divisible M}
  {P : Prescription X M}

omit [DecidableEq B] in
theorem flat (run : Checks U hn div q P) (x : Nat → X) :
    (P (word n x)).map Prod.fst = (parts (word n x)).flatMap (previous q) := by
  cases run with
  | start T p agre =>
    rw [show x = fun _ => () from Subsingleton.elim _ _,← agre.1,Start66.zero_eq]
    simp only [Start66.initial,List.map_map,Function.comp_def]
    exact List.map_id _
  | answer _ c e _ _ _ _ =>
    exact next_signs div c.recipe (fun bs => e (bs.map c.l.prior) bs) x
  | fixed _ _ _ r _ b _ _ _ => exact next_signs div r b x

end EH26.Frame.Marks68
