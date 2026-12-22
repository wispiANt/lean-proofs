module

public import EH26.Basic51
public import EH26.Matrix51Data

/-! Pointwise field operations needed by the chart formulas. Each
argument may depend on arbitrary free inputs in the local context. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Local51
variable {X : Type} {i : Index} {C : Params K} {E : X → Env K}
  {D : Ready P} {f : Map P.N.F K} {y y' : X → List K} {z : X → Nat → K}

theorem term (t : Term) (e : X → Env K)
    (h : ∀ d i j, Fn C E (fun x => e x d i j)) :
    Fn C E (fun x => t.eval (ops K) (e x)) := by
  induction t with
  | int z => exact Fn.int z
  | var d i j => exact h d i j
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem sum {I : Type} (xs : List I) (p : X → I → K)
    (h : ∀ j, Fn C E (fun x => p x j)) :
    Fn C E (fun x => total xs (p x)) := by
  induction xs with
  | nil => exact Fn.zero
  | cons j _ ih => exact (h j).add ih

theorem apply_mat {m n : Nat} (M : X → Rect K m n) (v : X → Col K n)
    (hm : ∀ r j, Fn C E (fun x => M x r j)) (hv : ∀ j, Fn C E (fun x => v x j))
    (r : Fin m) : Fn C E (fun x => applyMat (M x) (v x) r) :=
  sum (List.finRange n) (fun x j => M x r j * v x j) (fun j => (hm r j).mul (hv j))

theorem compose_mat {m n k : Nat} (M : X → Rect K m n) (N : X → Rect K n k)
    (hm : ∀ r j, Fn C E (fun x => M x r j)) (hn : ∀ j s, Fn C E (fun x => N x j s))
    (r : Fin m) (s : Fin k) : Fn C E (fun x => EH26.Frame.compose (M x) (N x) r s) :=
  sum (List.finRange n) (fun x j => M x r j * N x j s) (fun j => (hm r j).mul (hn j s))

namespace Data
variable (a : Data D f i C)
include a

theorem reference (b : B) (j : Fin (width (.play s l) deg)) :
    Fn C E (fun _ => P.layout.vector (rows P f) (D.blocks.plan.ref b) j) := by
  apply term (P.layout.terms j) (fun _ d _ k =>
    if d = 0 then (rows P f).X (D.blocks.plan.ref b) k else (rows P f).Z (D.blocks.plan.ref b) k)
  intro d _ k
  by_cases m : d = 0
  · simp only [if_pos m]
    exact Fn.const _ (a.X _ _)
  simp only [if_neg m]
  exact Fn.const _ (a.refZ _ _)

theorem raw (hz : ∀ k, Fn C E (fun x => z x k)) (j : Fin (width (.play s l) deg)) :
    Fn C E (fun x => Chart50.raw D f i (z x) j) := by
  apply term (P.layout.terms j) (fun x d _ k =>
    if d = 0 then (rows P f).X (D.blocks.plan.visit i) k else z x k)
  intro d _ k
  by_cases m : d = 0
  · simp only [if_pos m]
    exact Fn.const _ (a.X _ _)
  simp only [if_neg m]
  exact hz _

theorem basis (hy : Tuple C E y P.N.vs.length)
    {e : Move49.Expr P.N.F} (m : e ∈ D.V.es) :
    Fn C E (fun x => e.evalOver f (y x)) := by
  have coeff : ∀ p ∈ e.coeffs, C.ok (f.map p) :=
    fun p n => a.coeff p (List.mem_flatMap.mpr ⟨e,m,n⟩)
  clear m
  induction e with
  | coeff p => exact Fn.const _ (coeff p (.head _))
  | coord j => exact hy.2 j
  | add _ _ u v =>
    exact (u (fun _ n => coeff _ (List.mem_append_left _ n))).add
      (v (fun _ n => coeff _ (List.mem_append_right _ n)))
  | mul _ _ u v =>
    exact (u (fun _ n => coeff _ (List.mem_append_left _ n))).mul
      (v (fun _ n => coeff _ (List.mem_append_right _ n)))

end Data

end EH26.Frame.Matrix51
