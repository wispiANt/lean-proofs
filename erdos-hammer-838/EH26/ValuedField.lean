module

public import EH26.ValuedAbstract

/-! Eliminate an existential field quantifier from a mixed decision tree.
At a leaf we bind every value on this branch as a fresh group parameter. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Test Trajectory

def solve (p : Sentence) (l : Literals) : Test Bool :=
  let ts := terms l
  groups ts.length (both (fiber 0 p ts) (labels ts.length 0 l))

variable (v : Valuation F G) (e : Env F) (u : Nat → G)
    (o : Onto v) (iv : P.IVT F) (d : Divisible G) (nz : Nonzero G)

include o iv d nz in
theorem solve_iff (p : Sentence) (l : Literals) :
    run v e u (solve p l) = true ↔
      ∃ x, p.holds (ops F) (adj e x) ∧ holds v (adj e x) u l := by
  rw [solve,groups_iff v e u d nz]
  simp only [both_iff,fiber_iff v o iv]
  constructor
  · rintro ⟨w,k,⟨x,h,z⟩,q⟩
    exact ⟨x,h,(labels_iff v (adj e x) u k e _ _ z).mp q⟩
  · rintro ⟨x,h,q⟩
    obtain ⟨w,k,z⟩ := fill u (obs v (adj e x) (terms l))
    have len : (obs v (adj e x) (terms l)).length = (terms l).length := by simp [obs]
    rw [len] at k z
    exact ⟨w,k,⟨x,h,z.symm⟩,(labels_iff v (adj e x) u k e _ _ z.symm).mpr q⟩

def require (t : Term) : Sign → Sentence
  | .zero => .equal t (.int 0)
  | .pos => .less (.int 0) t
  | .neg => .less t (.int 0)

theorem require_iff (t : Term) (s : Sign) :
    (require t s).holds (ops F) e ↔ sign (t.eval (ops F) e) = s := by
  cases s <;> simp only [require,Sentence.holds,Term.eval,Subst.zero,
    show (ops F).lt = (· < ·) by rfl,sign] <;> grind

def choose (f : Sign → Test Bool) := either (f .neg) (either (f .zero) (f .pos))

theorem choose_iff (f : Sign → Test Bool) :
    run v e u (choose f) = true ↔ ∃ s, run v e u (f s) = true := by
  rw [choose,either_iff,either_iff]
  constructor
  · rintro (h|h|h)
    · exact ⟨.neg,h⟩
    · exact ⟨.zero,h⟩
    · exact ⟨.pos,h⟩
  rintro ⟨s,h⟩
  cases s <;> simp [h]

def paths : Test Bool → Sentence → Literals → Test Bool
  | .leaf b, p, l => if b then solve p l else .leaf false
  | .ask t f, p, l => choose fun s => paths (f s) (.both p (require t s)) l
  | .lt a y n, p, l => either (paths y p ((a,true)::l)) (paths n p ((a,false)::l))

include o iv d nz in
theorem paths_iff (t : Test Bool) (p : Sentence) (l : Literals) :
    run v e u (paths t p l) = true ↔ ∃ x, p.holds (ops F) (adj e x) ∧
      holds v (adj e x) u l ∧ run v (adj e x) u t = true := by
  induction t generalizing p l with
  | leaf b =>
    cases b <;> simp [paths,run,solve_iff v e u o iv d nz]
  | ask t f ih =>
    rw [paths,choose_iff]
    simp only [ih,Sentence.holds,require_iff,run]
    constructor
    · rintro ⟨s,x,⟨h,rfl⟩,k,q⟩
      exact ⟨x,h,k,q⟩
    rintro ⟨x,h,k,q⟩
    exact ⟨_,x,⟨h,rfl⟩,k,q⟩
  | lt a y n ha hb =>
    rw [paths,either_iff,ha,hb]
    simp only [holds,List.forall_mem_cons,run]
    grind

def field (p : Test Bool) := paths p (.truth true) []

include o iv d nz in
theorem field_iff (p : Test Bool) :
    run v e u (field p) = true ↔ ∃ x, run v (adj e x) u p = true := by
  simp [field,paths_iff v e u o iv d nz,Sentence.holds,holds]

end EH26.Valued
