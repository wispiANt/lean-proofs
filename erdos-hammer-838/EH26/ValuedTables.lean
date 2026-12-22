module

public import EH26.ValuedCompile

/-! A finite query suffices even for an infinite environment. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
open Menu

def width : Lin → Nat
  | .zero | .val _ => 0
  | .var i => i+1
  | .plus a b => width a + width b
  | .scale _ a => width a

def size : Test Bool → Nat
  | .leaf _ => 0
  | .ask _ f => size (f .neg) + size (f .zero) + size (f .pos)
  | .lt a y n => width a + size y + size n

def budget : List Row → Nat
  | [] => 0
  | r::rs => r.length + budget rs

theorem large {r : Row} {rs : List Row} (h : r ∈ rs) : r.length ≤ budget rs := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [budget]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    have := ih m; omega

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem coord_eq (u : Nat → G) (i n j : Nat) (h : j < n) :
    coordinate (targets u i n) j = u (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact ih (i+1) j (by omega)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem lin_eq (v : Valuation F G) (e : Env F) (u : Nat → G) (n : Nat)
    (a : Lin) (h : width a ≤ n) :
    a.eval v e (coordinate (targets u 0 n)) = a.eval v e u := by
  induction a with
  | zero | val => rfl
  | var i => simpa using! coord_eq u 0 n i h
  | plus a b ha hb =>
    rw [width] at h
    rw [Lin.eval,Lin.eval,ha (by omega),hb (by omega)]
  | scale _ _ ih => rw [Lin.eval,Lin.eval,ih h]

theorem run_eq (v : Valuation F G) (e : Env F) (u : Nat → G) (n : Nat)
    (p : Test Bool) (h : size p ≤ n) :
    Test.run v e (coordinate (targets u 0 n)) p = Test.run v e u p := by
  induction p with
  | leaf => rfl
  | ask a f ih =>
    rw [size] at h
    rw [Test.run,Test.run]
    apply ih
    cases sign (a.eval (ops F) e) <;> omega
  | lt l a b ha hb =>
    rw [size] at h
    rw [Test.run,Test.run,lin_eq v e u n l (by omega),ha (by omega),hb (by omega)]

theorem check_iff (h : Laws v) (a : State F G) (p : Formula) (t : Table)
    (good : Accurate v a (code p) t) :
    t.check (code p) = true ↔ eval v a p := by
  let n := size p.reduce + budget p.menu.rows
  have b : ∀ r ∈ p.menu.rows, answers (obs v a.1 p.observations ++ targets a.2 0 n) r =
      t.answers r := by
    intro r m
    apply Bool.eq_iff_iff.mpr
    rw [answers,decide_eq_true_eq,dot_append r _ n _ (by have := large m; unfold n;omega)]
    exact good.2 _ m
  rw [Table.check,code]
  change run t.signs t.answers p.menu = true ↔ _
  rw [Formula.table_iff h a.1 _ _ _ _ good.1 b,← Formula.reduce_iff h,
    run_eq _ _ _ n p.reduce (by unfold n;omega),Formula.reduce_iff h]
  rfl

variable {A B I : Type}

abbrev Tables (A I : Type) := Key A → List I → Code → Table

def tests (t : Tables A I) : Reader A I Code :=
  fun a is c => (t a is c).check c = true

def Uses (P : Key A → Nat → Code → Prop) : Index A B Code → Prop
  | .literal _ | .guard _ _ => True
  | .atom a is c => P a is.length c
  | .neg p | .block _ p => Uses P p
  | .both p q => Uses P p ∧ Uses P q

def Correct (v : Valuation F G) (w : World A I F G) (t : Tables A I)
    (a : Key A) (n : Nat) (c : Code) :=
  ∀ xs, xs.length = n → Accurate v (w a xs) c (t a xs c)

variable (v : Valuation F G) (h : Laws v) (g : B → List I → Prop) (ρ : Nat → I)
    (t : Tables A I)
include h

theorem encode_iff (w : World A I F G) (p : Body A B)
    (ok : Uses (Correct v w t) (encode p)) :
    (encode p).holds g (tests t) ρ ↔ p.holds g (reader v w) ρ := by
  induction p generalizing ρ with
  | literal | guard => rfl
  | atom a is p => exact check_iff h _ p _ (ok (is.map ρ) (List.length_map _))
  | neg _ ih => exact not_congr (ih ρ ok)
  | both _ _ ih jh => exact and_congr (ih ρ ok.1) (jh ρ ok.2)
  | block n _ ih => exact exists_congr fun _ => ih _ ok

theorem Source.compile_iff (alphabet : List I) (all : ∀ i, i ∈ alphabet)
    (data : A → List I → State F G) (seed : A) (p : Source A B)
    (ok : Uses (Correct v (world data) t) (p.compile seed)) :
    (p.compile seed).holds g (tests t) ρ ↔ p.holds v (world data) g ρ :=
  (encode_iff v h g ρ t (world data) _ ok).trans
    (p.eliminate_iff v h (world data) g ρ alphabet all seed _ (world_good data))

end Indexed
end EH26.Valued
