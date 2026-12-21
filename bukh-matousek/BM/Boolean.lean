module

public import BM.Statement
public import BM.CompileThin
public import BM.Dominance

@[expose] public section

/-! Boolean evaluation by finite alternatives of simultaneous sign tests.
An accepting alternative commits to just the atoms it needs. -/
namespace BM.Compile
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind

def Holds (ss : List Sign) (Q : Scale.Test → Prop) (o : Options) :=
  ∃ ps ∈ o ss, ∀ t ∈ ps, Q t

variable (ss : List Sign) (Q : Scale.Test → Prop)

theorem conjoin_iff (p q : Options) :
    Holds ss Q (conjoin p q) ↔ Holds ss Q p ∧ Holds ss Q q := by
  constructor
  · rintro ⟨zs,m,h⟩
    obtain ⟨xs,mx,a⟩ := List.mem_flatMap.mp m
    obtain ⟨ys,my,rfl⟩ := List.mem_map.mp a
    exact ⟨⟨xs,mx,(List.forall_mem_append.mp h).1⟩,ys,my,(List.forall_mem_append.mp h).2⟩
  · rintro ⟨⟨xs,mx,h⟩,ys,my,k⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨xs,mx,List.mem_map.mpr ⟨ys,my,rfl⟩⟩,
      List.forall_mem_append.mpr ⟨h,k⟩⟩

theorem disjoin_iff (p q : Options) :
    Holds ss Q (disjoin p q) ↔ Holds ss Q p ∨ Holds ss Q q := by
  simp only [Holds,disjoin,List.mem_append]
  grind

theorem every_iff {A : Type} (xs : List A) (o : A → Options) :
    Holds ss Q (every xs o) ↔ ∀ x ∈ xs, Holds ss Q (o x) := by
  induction xs with
  | nil => simp [Holds,every]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    exact conjoin_iff ss Q _ _

theorem bySign_iff (o : Sign → Options) (target : Sign) (b : Bool) :
    Holds ss Q (bySign o target b) ↔
      ∃ s, (s = target ↔ b = true) ∧ Holds ss Q (o s) := by
  have mem (s : Sign) :
      s ∈ ([Sign.neg,.zero,.pos].filter (fun s => decide (s = target) == b)) ↔
      (s = target ↔ b = true) := by
    cases s <;> cases target <;> cases b <;> decide
  constructor
  · rintro ⟨ps,m,h⟩
    obtain ⟨s,u,v⟩ := List.mem_flatMap.mp m
    exact ⟨s,(mem s).mp u,_,v,h⟩
  · rintro ⟨s,u,ps,v,h⟩
    exact ⟨ps,List.mem_flatMap.mpr ⟨s,(mem s).mpr u,v⟩,h⟩

variable {k d : Nat}

variable {F : Type} [Lean.Grind.Field F] [LT F] (e : Env F)
    (o : Poly k d → Sign → Options)

noncomputable def reading (e : Env F) (p : Poly k d) :=
  sign ((p.code (List.finRange k)).eval (ops F) e)

def truth (e : Env F) (p : Formula k d) :=
  (p.code (List.finRange k)).holds (ops F) e

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem truth_eq (p q : Poly k d) :
    truth e (.eq p q) ↔ reading e (difference p q) = .zero := by
  simp only [truth,reading,difference,Formula.code,Sentence.holds,Poly.code,Term.eval,
    ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,sign]
  grind

theorem truth_lt (p q : Poly k d) :
    truth e (.lt p q) ↔ reading e (difference p q) = .neg := by
  simp only [truth,reading,difference,Formula.code,Sentence.holds,Poly.code,Term.eval,
    ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,sign]
  grind

theorem formula_sound (p : Formula k d) (b : Bool)
    (ok : ∀ q ∈ Lift.atoms p, ∀ s, Holds ss Q (o q s) → reading e q = s)
    (h : Holds ss Q (formula o p b)) : truth e p ↔ b = true := by
  induction p generalizing b with
  | eq p q =>
    rw [formula,bySign_iff] at h
    obtain ⟨s,hs,t⟩ := h
    rw [truth_eq,ok _ (by simp [difference,Lift.atoms]) s t]
    exact hs
  | lt p q =>
    rw [formula,bySign_iff] at h
    obtain ⟨s,hs,t⟩ := h
    rw [truth_lt,ok _ (by simp [difference,Lift.atoms]) s t]
    exact hs
  | neg p ih =>
    rw [formula] at h
    change (¬ truth e p) ↔ b = true
    rw [ih _ ok h]
    cases b <;> simp
  | both p q ip iq =>
    rw [Lift.atoms,List.forall_mem_append] at ok
    change truth e p ∧ truth e q ↔ b = true
    cases b with
    | true =>
      rw [formula,conjoin_iff] at h
      rw [ip true ok.1 h.1,iq true ok.2 h.2]; simp
    | false =>
      rw [formula,disjoin_iff] at h
      rcases h with h|h
      · rw [ip false ok.1 h]; simp
      · rw [iq false ok.2 h]; simp

theorem formula_complete (p : Formula k d) (b : Bool)
    (ok : ∀ q ∈ Lift.atoms p, Holds ss Q (o q (reading e q)))
    (h : truth e p ↔ b = true) : Holds ss Q (formula o p b) := by
  induction p generalizing b with
  | eq p q =>
    rw [formula,bySign_iff]
    exact ⟨_,(truth_eq e p q).symm.trans h,ok _ (by simp [difference,Lift.atoms])⟩
  | lt p q =>
    rw [formula,bySign_iff]
    exact ⟨_,(truth_lt e p q).symm.trans h,ok _ (by simp [difference,Lift.atoms])⟩
  | neg p ih =>
    rw [formula]
    apply ih _ ok
    change (¬ truth e p) ↔ b = true at h
    cases b <;> simp_all
  | both p q ip iq =>
    rw [Lift.atoms,List.forall_mem_append] at ok
    change truth e p ∧ truth e q ↔ b = true at h
    cases b with
    | true =>
      rw [formula,conjoin_iff]
      obtain ⟨a,c⟩ := h.mpr rfl
      exact ⟨ip true ok.1 (by simp [a]),iq true ok.2 (by simp [c])⟩
    | false =>
      rw [formula,disjoin_iff]
      by_cases a : truth e p
      · have c : ¬ truth e q := fun t => Bool.false_ne_true (h.mp ⟨a,t⟩)
        exact .inr (iq false ok.2 (by simp [c]))
      exact .inl (ip false ok.1 (by simp [a]))

end BM.Compile
