module

public import EH26.UniBase

/-! Polynomial functions. Finite root support by synthetic division. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

abbrev ev (l : List F) (x : F) := Poly.eval (ops F) x l

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
@[simp] theorem ev_nil (x : F) : ev [] x = 0 := Lean.Grind.Ring.intCast_zero
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
@[simp] theorem ev_cons (b : F) (l : List F) (x : F) :
    ev (b::l) x = b + x * ev l x := rfl

structure P (F : Type) [Lean.Grind.Field F] [LT F] where
  f : F → F
  rep : ∃ l, ∀ x, f x = ev l x

instance : CoeFun (P F) (fun _ => F → F) := ⟨P.f⟩

namespace P
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem ext {p q : P F} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact funext h

def H (l : List F) : P F := ⟨ev l,l,fun _ => rfl⟩
def C (a : F) : P F :=
  ⟨fun _ => a,[a],fun x => (Poly.eval_scalar (ringOps F) x a).symm⟩
def X : P F := ⟨id,[0,1],by intro x; simp only [ev_cons,ev_nil,id_eq]; grind⟩
instance : Zero (P F) := ⟨C 0⟩
instance : Add (P F) := ⟨fun p q => ⟨fun x => p x + q x, by
  obtain ⟨l,h⟩ := p.rep
  obtain ⟨k,e⟩ := q.rep
  exact ⟨Poly.add (ops F) l k,fun x => by rw [h,e]; exact (Poly.eval_add (ringOps F) x l k).symm⟩⟩⟩
instance : Mul (P F) := ⟨fun p q => ⟨fun x => p x * q x, by
  obtain ⟨l,h⟩ := p.rep
  obtain ⟨k,e⟩ := q.rep
  exact ⟨Poly.mul (ops F) l k,fun x => by rw [h,e]; exact (Poly.eval_mul (ringOps F) x l k).symm⟩⟩⟩
instance : Neg (P F) := ⟨fun p => ⟨fun x => -p x, by
  obtain ⟨l,h⟩ := p.rep
  refine ⟨Poly.scale (ops F) (-1) l,fun x => ?_⟩
  rw [h,ev,ev,Poly.eval_scale (ringOps F)]
  simp only [ops]; grind⟩⟩

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
@[simp] theorem val_H (l : List F) (x : F) : H l x = ev l x := rfl
@[simp] theorem val_zero (x : F) : (0:P F) x = 0 := rfl
@[simp] theorem val_C (a x : F) : C a x = a := rfl
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
@[simp] theorem val_X (x : F) : X x = x := rfl
@[simp] theorem val_add (p q : P F) (x : F) : (p+q) x = p x + q x := rfl
@[simp] theorem val_mul (p q : P F) (x : F) : (p*q) x = p x * q x := rfl
@[simp] theorem val_neg (p : P F) (x : F) : (-p) x = -p x := rfl

def lin (a : F) := X + C (-a)
@[simp] theorem val_lin (a x : F) : lin a x = x-a := by simp only [lin,val_add,val_X,val_C]; grind

def sec (a : F) : List F → List F
  | [] => []
  | _::[] => []
  | _::c::l => ev (c::l) a :: sec a (c::l)
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sec_len (a b : F) (l : List F) : (sec a (b::l)).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => rw [sec,List.length_cons,ih,List.length_cons]

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sec_cons (x a b : F) (l : List F) :
    ev (sec a (b::l)) x = ev l a + x * ev (sec a l) x := by
  cases l with
  | nil => simp only [sec,ev_nil]; grind
  | cons => rfl

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem factor (l : List F) (x a : F) : ev l x = ev l a + (x-a) * ev (sec a l) x := by
  induction l with
  | nil => simp only [ev_nil,sec]; grind
  | cons b l ih => rw [sec_cons,ev_cons,ev_cons,ih]; grind

theorem finite_aux (n : Nat) (l : List F) (hl : l.length ≤ n) (h : H l ≠ 0) :
    ∃ xs : List F, ∀ x, ev l x = 0 → x ∈ xs := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l; exact absurd (ext (fun x => ev_nil x)) h
  | succ n ih =>
    by_cases hx : ∃ x, ev l x = 0
    · obtain ⟨a,ha⟩ := hx
      have hs : H (sec a l) ≠ 0 := by
        intro e
        apply h; apply ext; intro x
        have t : ev (sec a l) x = 0 := congrArg (fun p : P F => p x) e
        rw [val_H,factor l x a,t,ha,val_zero]; grind
      have len : (sec a l).length ≤ n := by
        cases l <;> simp_all only [sec_len,List.length_cons,Nat.succ_le_succ_iff,sec,List.length_nil,Nat.zero_le]
      obtain ⟨xs,hxs⟩ := ih _ len hs
      refine ⟨a::xs,fun x e => List.mem_cons.mpr ?_⟩
      rw [factor l x a,ha,AddCommMonoid.zero_add] at e
      cases Lean.Grind.Field.of_mul_eq_zero e with
      | inl t => left; grind
      | inr t => exact .inr (hxs _ t)
    · exact ⟨[],fun x e => False.elim (hx ⟨x,e⟩)⟩

theorem finite (p : P F) : ∃ xs : List F, xs.Nodup ∧ ∀ x, x ∈ xs ↔ p ≠ 0 ∧ p x = 0 := by
  by_cases h : p = 0
  · exact ⟨[],by simp [h]⟩
  obtain ⟨l,r⟩ := p.rep
  have e : p = H l := ext r
  subst p
  obtain ⟨xs,hxs⟩ := finite_aux _ l (Nat.le_refl _) h
  suffices ∀ ys : List F, ∃ zs : List F, zs.Nodup ∧ ∀ x, x ∈ zs ↔ x ∈ ys ∧ ev l x = 0 by
    obtain ⟨zs,d,m⟩ := this xs
    exact ⟨zs,d,fun x => (m x).trans ⟨fun t => ⟨h,t.2⟩,fun t => ⟨hxs _ t.2,t.2⟩⟩⟩
  intro ys
  induction ys with
  | nil => exact ⟨[],by simp⟩
  | cons a ys ih =>
    obtain ⟨zs,d,m⟩ := ih
    by_cases t : ev l a = 0 ∧ a ∉ zs
    · exact ⟨a::zs,List.nodup_cons.mpr ⟨t.2,d⟩,fun x => by rw [List.mem_cons,List.mem_cons,m]; grind⟩
    · exact ⟨zs,d,fun x => by rw [List.mem_cons,m]; grind⟩

def roots (p : P F) := p.finite.choose
theorem nodup (p : P F) : p.roots.Nodup := p.finite.choose_spec.1
theorem mem (p : P F) (x : F) : x ∈ p.roots ↔ p ≠ 0 ∧ p x = 0 := p.finite.choose_spec.2 x

theorem above (xs : List F) : ∃ x, ∀ y ∈ xs, y < x := by
  have := OrderedRing.zero_lt_one (R:=F)
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨x,h⟩ := ih
    by_cases t : a < x
    · exact ⟨x,by simp [t]; exact h⟩
    · refine ⟨a+1,fun y hy => ?_⟩
      cases List.mem_cons.mp hy with
      | inl => grind
      | inr r => have := h y r; grind

theorem mul_ne {p q : P F} (a : p ≠ 0) (b : q ≠ 0) : p*q ≠ 0 := by
  obtain ⟨x,h⟩ := above (p.roots ++ q.roots)
  intro e
  have t : p x * q x = 0 := congrArg (fun r : P F => r x) e
  have k : x ∈ p.roots ++ q.roots := by
    rw [List.mem_append,mem,mem]
    cases Lean.Grind.Field.of_mul_eq_zero t <;> grind
  have := h x k
  grind

theorem cancel {p q r : P F} (h : p ≠ 0) (e : p*q = p*r) : q = r := by
  by_cases t : q + -r = 0
  · apply ext; intro x
    have := congrArg (fun f : P F => f x) t
    simp only [val_add,val_neg,val_zero] at this; grind
  · exfalso; apply mul_ne h t; apply ext; intro x
    have := congrArg (fun f : P F => f x) e
    simp only [val_mul,val_zero,val_add,val_neg] at this ⊢; grind

theorem lin_ne (a : F) : lin a ≠ 0 := by
  intro e
  have := congrArg (fun f : P F => f (a+1)) e
  simp only [val_lin,val_zero] at this
  have := Lean.Grind.Field.zero_ne_one (α:=F)
  grind

end P
end EH26.Sweep.Scalar.Field.Uni
