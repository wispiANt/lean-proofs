module

public import EH26.Basis49Transfer
public import EH26.Move49
public import EH26.Place49Cells

/-! Choose the actual polynomials once, including all the
coefficient supports, before choosing any reference or reserve blocks. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Cells.Fiber Field47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {r : World C F} {vs : List F} {σ : Auto r.color} {p q : Index → Prop}
open Basis49 Place49 Cells Natural

inductive Expr (F : Type) where
  | coeff (c : F)
  | coord (i : Nat)
  | add (a b : Expr F)
  | mul (a b : Expr F)

namespace Expr
def coeffs : Expr F → List F
  | coeff c => [c]
  | coord _ => []
  | add a b | mul a b => a.coeffs ++ b.coeffs

def apply (X : List F) : Expr F → F
  | coeff c => c
  | coord i => X[i]?.getD 0
  | add a b => a.apply X + b.apply X
  | mul a b => a.apply X * b.apply X

variable {A : F → Prop}

omit [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem realize {x : F} (h : Basis49.Poly A vs x) :
    ∃ e : Expr F, (∀ c ∈ e.coeffs, A c) ∧ e.apply vs = x := by
  induction h with
  | const a => exact ⟨.coeff _,by simpa [coeffs] using a,rfl⟩
  | var a =>
    obtain ⟨i,m⟩ := List.getElem?_of_mem a
    exact ⟨.coord i,by simp [coeffs],by simp [apply,m]⟩
  | add _ _ a b =>
    obtain ⟨e,h,rfl⟩ := a
    obtain ⟨f,k,rfl⟩ := b
    exact ⟨.add e f,fun c m => (List.mem_append.mp m).elim (h c) (k c),rfl⟩
  | mul _ _ a b =>
    obtain ⟨e,h,rfl⟩ := a
    obtain ⟨f,k,rfl⟩ := b
    exact ⟨.mul e f,fun c m => (List.mem_append.mp m).elim (h c) (k c),rfl⟩

omit [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem realizeList (γ : List F) (h : ∀ x ∈ γ, Basis49.Poly A vs x) :
    ∃ es : List (Expr F), (∀ c ∈ es.flatMap coeffs, A c) ∧ es.map (apply vs) = γ := by
  induction γ with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    obtain ⟨e,u,rfl⟩ := realize a
    obtain ⟨es,v,rfl⟩ := ih b
    exact ⟨e::es,fun c m => (List.mem_append.mp m).elim (u c) (v c),rfl⟩
end Expr

attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable (M : Model C)

/-- Fixed representatives of γ, with their definitions and a range
containing no support positions. -/
structure Range where
  start : Index → Prop
  gap : Gap start
  J : Window
  early : ∀ i, start i → i < J.a
  es : List (Expr M.F)
  size : es.length ≤ M.vs.length
  coeff : ∀ c ∈ es.flatMap Expr.coeffs, cutField M.r start c
  s : Support
  guard : ∀ i ∈ s.zs, start i
  defs : ∀ c ∈ es.flatMap Expr.coeffs, (data M.r).Defines s c
  avoid : ∀ i ∈ positions s, start i ∨ J.b < i
  basis : ∀ q, Gap q → Within q J → Basis (cutField M.r q) M.vs (es.map (Expr.apply M.vs))

theorem chooseRange (W : Window) : Nonempty (Range M) := by
  obtain ⟨p,gp,_⟩ := Place49.gap W
  obtain ⟨γ,len,b⟩ := exists_basis (show Closed (cutField M.r p) from closed _) M.vs
  obtain ⟨es,c,e⟩ := Expr.realizeList γ (fun x m => (b.good x m).1)
  obtain ⟨s,z,d⟩ := unite (data M.r) p (es.flatMap Expr.coeffs)
    (fun x m => support (data M.r) p x (c x m))
  obtain ⟨J,early,a,u⟩ := uniform (positions s) M.good gp b
  have size : es.length ≤ M.vs.length := by simpa [← e] using len
  exact ⟨p,gp,J,early,es,size,c,s,z,d,a,by rw [e]; exact u⟩

end EH26.Frame.Move49
