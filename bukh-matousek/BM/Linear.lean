module

public import BM.Statement
public import BM.Projection

@[expose] public section

/-! Finite direction feasibility for a fixed scale table. Rows at a test
are supplied in order from largest to smallest scale. -/
namespace BM.Directions
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field
open Test

variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

omit [LT G] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem form_eq (v : Valuation F G) (e : Env F) (xs : List G) (r : Row) :
    (form r 0).eval v e (coordinate xs) = dot r xs := by
  suffices ∀ i, (form r i).eval v e (coordinate xs) = dot r (xs.drop i) by
    simpa using this 0
  intro i
  induction r generalizing i with
  | nil => rfl
  | cons a r ih =>
    rw [form,Lin.eval,Lin.eval,Lin.eval,ih,coordinate]
    by_cases lt : i < xs.length
    · rw [List.getElem?_eq_getElem lt,← List.getElem_cons_drop lt]
      rfl
    · simp [List.drop_eq_nil_of_le (show xs.length ≤ i by omega),
        List.drop_eq_nil_of_le (show xs.length ≤ i+1 by omega),List.getElem?_eq_none (show xs.length ≤ i by omega),Linear.empty,
        IntModule.zsmul_zero,AddCommMonoid.zero_add]

def satisfies (xs : List G) (s : Sign) : List Row → Prop
  | [] => s = .zero
  | r::rs => (dot r xs < 0 ∧ s = .neg) ∨ (0 < dot r xs ∧ s = .pos) ∨
      (dot r xs = 0 ∧ satisfies xs s rs)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem lex_iff (v : Valuation F G) (e : Env F) (xs : List G) (s : Sign) (rs : List Row) :
    run v e (coordinate xs) (lex s rs) = true ↔ satisfies xs s rs := by
  induction rs with
  | nil => simp [lex,run,satisfies]
  | cons r rs ih =>
    rw [lex,run,form_eq,less_eq,form_eq,Lin.eval,satisfies]
    split
    · simp only [run,decide_eq_true_eq]; grind
    split
    · simp only [run,decide_eq_true_eq]; grind
    rw [ih]; grind

theorem system_iff (v : Valuation F G) (e : Env F) (xs : List G) (cs : List Constraint) :
    run v e (coordinate xs) (system cs) = true ↔
      ∀ c ∈ cs, satisfies xs c.2 c.1 := by
  induction cs with
  | nil => simp [system,run]
  | cons c cs ih =>
    obtain ⟨rs,s⟩ := c
    rw [system,both_iff,lex_iff,ih,List.forall_mem_cons]

theorem eliminate (h : Laws v) (e : Env F) (n : Nat) (t : Test Bool) :
    run v e (coordinate []) (groups n t) = true ↔
      ∃ xs : List G, xs.length = n ∧ run v e (coordinate xs) t = true := by
  induction n generalizing t with
  | zero => simp [groups]
  | succ n ih =>
    rw [groups,ih]
    simp only [group_iff v e _ h.div h.nz]
    have eq (x : G) (xs : List G) : cons x (coordinate xs) = coordinate (x::xs) := by
      funext i; cases i <;> rfl
    simp only [eq]
    constructor
    · rintro ⟨xs,k,x,p⟩
      exact ⟨x::xs,by simp [k],p⟩
    · rintro ⟨_|⟨x,xs⟩,k,p⟩
      · simp at k
      exact ⟨xs,by simpa using k,x,p⟩

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem zeros (n : Nat) (r : Row) : dot r (List.replicate n (0 : G)) = 0 := by
  induction r generalizing n with
  | nil => rfl
  | cons a r ih =>
    cases n <;> simp [List.replicate_succ,dot,ih,IntModule.zsmul_zero,AddCommMonoid.zero_add]

theorem correct (h : Laws v) (n : Nat) (cs : List Constraint) :
    check n cs = true ↔
      ∃ xs : List G, xs.length = n ∧ ∀ c ∈ cs, satisfies xs c.2 c.1 := by
  let e := Sweep.Scalar.empty (Uni.ops F)
  let t := groups n (system cs)
  have z : Menu.answers (obs v e t.polys ++ []) = fun _ => false := by
    funext r
    rw [List.append_nil,Joint.closed_obs h.ivt,Menu.answers,zeros]
    simp; grind
  have key := Menu.run_eq v e [] t.polys t (List.Subset.refl _)
  rw [z,Joint.closed_sign h.ivt] at key
  rw [check,key]
  exact (eliminate h e n (system cs)).trans (exists_congr fun xs =>
    and_congr_right fun _ => system_iff v e xs cs)
end BM.Directions
