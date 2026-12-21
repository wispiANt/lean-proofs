module

public import BM.Statement
public import EH26.ValuedGroup
public import EH26.ValuedFiber

@[expose] public section

/-! Split a conjunction into a field formula with a tuple of values
and a list of group literals on that tuple and the old parameters. -/
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Test

variable (v : Valuation F G) (e : Env F) (u : Nat → G)

theorem groups_iff (d : Divisible G) (nz : Nonzero G) (n : Nat) (p : Test Bool) :
    run v e u (groups n p) = true ↔
      ∃ w : Nat → G, (∀ i, w (n+i) = u i) ∧ run v e w p = true := by
  induction n generalizing p with
  | zero =>
    constructor
    · exact fun h => ⟨u,by simp,h⟩
    rintro ⟨w,k,h⟩
    have t : w = u := funext fun i => by simpa using k i
    subst w; exact h
  | succ n ih =>
    rw [groups,ih]
    simp only [group_iff v e _ d nz]
    constructor
    · rintro ⟨w,k,x,h⟩
      refine ⟨cons x w,fun i => ?_,h⟩
      rw [Nat.succ_add,cons,k]
    rintro ⟨w,k,h⟩
    refine ⟨fun i => w (i+1),fun i => by simpa only [Nat.succ_add] using k i,w 0,?_⟩
    rwa [show cons (w 0) (fun i => w (i+1)) = w by funext i; cases i <;> rfl]

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem fill (xs : List G) : ∃ w : Nat → G, (∀ i, w (xs.length+i) = u i) ∧
    targets w 0 xs.length = xs := by
  induction xs with
  | nil => exact ⟨u,by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨w,k,q⟩ := ih
    refine ⟨cons x w,fun i => by rw [List.length_cons,Nat.succ_add,cons,k],?_⟩
    have h (i n : Nat) : targets (cons x w) (i+1) n = targets w i n := by
      induction n generalizing i <;> simp_all only [targets,cons]
    rw [List.length_cons,targets,cons,h,q]

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem targets_split (w : Nat → G) (i : Nat) (ts rs : List Term) :
    obs v e (ts ++ rs) = targets w i (ts ++ rs).length ↔
      obs v e ts = targets w i ts.length ∧
      obs v e rs = targets w (i+ts.length) rs.length := by
  induction ts generalizing i with
  | nil => simp [obs,targets]
  | cons t ts ih =>
    simp only [obs,List.map_cons,List.cons_append,List.length_cons,targets,List.cons.injEq]
    simp only [obs] at ih
    rw [ih,show i+1+ts.length = i+(ts.length+1) by omega,and_assoc]

variable {n : Nat} {w : Nat → G} (k : ∀ i, w (n+i) = u i) (f : Env F)
include k

theorem Lin.label_eq (i : Nat) (l : Lin)
    (z : obs v e l.terms = targets w i l.terms.length) :
    (label n i l).eval v f w = l.eval v e u := by
  induction l generalizing i with
  | zero => rfl
  | var => exact k _
  | val t => simp [obs,terms,targets] at z; exact z.symm
  | plus a b ha hb =>
    obtain ⟨p,q⟩ := (targets_split v e w i a.terms b.terms).mp z
    rw [label,eval,eval,ha i p,hb _ q]
  | scale r a ha => rw [label,eval,eval,ha i z]

def holds (v : Valuation F G) (e : Env F) (u : Nat → G) (l : Literals) :=
  ∀ p ∈ l, p.1.eval v e u < 0 ↔ p.2 = true

theorem labels_iff (i : Nat) (l : Literals)
    (z : obs v e (terms l) = targets w i (terms l).length) :
    run v f w (labels n i l) = true ↔ holds v e u l := by
  induction l generalizing i with
  | nil => simp [labels,run,holds]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨h,t⟩ := (targets_split v e w i a.terms (terms l)).mp z
    rw [labels,both_iff,ih _ t,run,Lin.label_eq v e u k f i a h]
    simp only [holds,List.forall_mem_cons,run]
    split <;> grind

end EH26.Valued
