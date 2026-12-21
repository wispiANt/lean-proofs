module

public import BM.Statement
public import EH26.ValuedMenu

@[expose] public section

/-! Joint realization of signs and padded values. The common field tuple
is chosen once, outside all per-position tests. -/
namespace BM.Joint
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open EH26.Trajectory
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

theorem prescribe_iff (v : Valuation F G) (e : Env F) (u : Nat → G)
    (s : Term → Sign) (ts : List Term) (i : Nat) :
    (prescribe s ts i).holds v e u ↔
      (∀ t ∈ ts, Menu.signs e t = s t) ∧ obs v e ts = targets u i ts.length := by
  induction ts generalizing i with
  | nil => simp [prescribe,Formula.holds,Sentence.holds,obs,targets]
  | cons t ts ih =>
    simp only [prescribe,Formula.holds,require_iff,Lin.eval,ih,List.forall_mem_cons,
      List.length_cons,targets,obs,List.map_cons,List.cons.injEq,Menu.signs]
    grind

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem bind_iff (v : Valuation F G) (e : Env F) (u : Nat → G) (n : Nat) (p : EH26.Valued.Formula) :
    (bindFields n p).holds v e u ↔
      ∃ cs : List F, cs.length = n ∧ p.holds v (cs.foldl adj e) u := by
  induction n generalizing e with
  | zero => simp [bindFields]
  | succ n ih =>
    simp only [bindFields,Formula.holds,ih]
    constructor
    · rintro ⟨x,cs,h,k⟩
      exact ⟨x::cs,by simp [h],k⟩
    · rintro ⟨_|⟨x,cs⟩,h,k⟩
      · simp at h
      exact ⟨x,cs,by simpa using h,k⟩

noncomputable def pack (cs : List F) := cs.foldl adj (empty (ops F))

theorem common_iff (h : Laws v) (n : Nat) (s : Term → Sign) (ts : List Term)
    (u : Nat → G) :
    Test.run v (empty (ops F)) u (common n s ts).reduce = true ↔
      ∃ cs : List F, cs.length = n ∧ (∀ t ∈ ts, Menu.signs (pack cs) t = s t) ∧
        obs v (pack cs) ts = targets u 0 ts.length := by
  simp only [common,Formula.reduce_iff h,bind_iff,prescribe_iff,pack]

end BM.Joint
