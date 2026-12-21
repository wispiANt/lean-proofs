module

public import EH26.UniRoot

@[expose] public section

/-! Secants, derivatives and leading terms on polynomial functions. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

theorem H_cons (a : F) (l : List F) : H (a::l) = C a + X * H l := rfl

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem secant (a : F) (p : P F) : ∃ q : P F, ∀ x, p x = p a + (x-a)*q x := by
  obtain ⟨l,h⟩ := p.rep
  exact ⟨H (sec a l),fun x => by rw [h,h]; exact factor l x a⟩

def slope (a : F) (p : P F) := (secant a p).choose
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem tangent (a : F) (p : P F) (x : F) :
    p x = p a + (x-a)*slope a p x := (secant a p).choose_spec x

theorem slope_eq {a : F} {p q : P F} (h : ∀ x, p x = p a + (x-a)*q x) : slope a p = q := by
  apply cancel (lin_ne a)
  apply ext; intro x; simp only [val_mul,val_lin]
  have := tangent a p x
  have := h x
  grind

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem ident (p : P F) : ∃ l, p = H l := by
  obtain ⟨l,h⟩ := p.rep; exact ⟨l,ext h⟩

theorem horner {M : P F → Prop} (base : M 0)
    (step : ∀ a p, M p → M (C a + X * p)) (p : P F) : M p := by
  obtain ⟨l,rfl⟩ := ident p
  induction l with
  | nil => rw [show H ([]:List F) = 0 from ext ev_nil]; exact base
  | cons a l ih => exact step _ _ ih

theorem derivative (p : P F) : ∃ q : P F, ∀ x, q x = slope x p x := by
  induction p using horner with
  | base =>
    refine ⟨0,fun x => ?_⟩
    rw [slope_eq (q:=0) (by intro y; simp only [val_zero]; grind)]
  | step a p ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨p + X * q,fun x => ?_⟩
    rw [slope_eq (q:=p + C x * slope x p) (by
      intro y
      have := tangent x p y
      simp only [val_add,val_mul,val_C,val_X]; grind)]
    simp only [val_add,val_mul,val_X,val_C,h]

def D (p : P F) := p.derivative.choose
theorem D_eq (p : P F) (x : F) : D p x = slope x p x := p.derivative.choose_spec x

theorem D_const (a : F) : D (C a) = 0 := by
  apply ext; intro x
  rw [D_eq,slope_eq (q:=0) (by intro y; simp only [val_C,val_zero]; grind)]

theorem D_step (a : F) (p : P F) : D (C a + X*p) = p + X * D p := by
  apply ext; intro x
  rw [D_eq,slope_eq (q:=p + C x * slope x p) (by
    intro y; have := tangent x p y
    simp only [val_add,val_mul,val_C,val_X]; grind)]
  simp only [val_add,val_mul,val_X,val_C,D_eq]

theorem D_lin (a : F) (p : P F) (x : F) :
    D (lin a * p) x = p x + (x-a) * D p x := by
  rw [D_eq,slope_eq (q:=p + C (x-a) * slope x p) (by
    intro y; have := tangent x p y
    simp only [val_add,val_mul,val_C,val_lin]; grind)]
  simp only [val_add,val_mul,val_C,D_eq]

def top : List F → F × Nat
  | [] => (0,0)
  | a::l => if H l = 0 then (a,0) else ((top l).1,(top l).2 + 1)

theorem parts {a b : F} {p q : P F} (e : C a + X*p = C b + X*q) : a = b ∧ p = q := by
  have t := congrArg (fun f : P F => f 0) e
  simp only [val_add,val_C,val_mul,val_X] at t
  have k : a = b := by grind
  refine ⟨k,cancel (lin_ne 0) ?_⟩
  apply ext; intro x
  have := congrArg (fun f : P F => f x) e
  simp only [val_add,val_C,val_mul,val_X,val_lin] at this ⊢; grind

theorem split_zero {a : F} {l : List F} : H (a::l) = 0 ↔ a = 0 ∧ H l = 0 := by
  have e : (0:P F) = C 0 + X*0 := by apply ext; intro; simp only [val_add,val_C,val_mul,val_X,val_zero]; grind
  constructor
  · intro h; exact parts (h.trans e)
  · rintro ⟨rfl,h⟩; rw [H_cons,h]; exact e.symm

theorem top_zero (l : List F) (h : H l = 0) : top l = (0,0) := by
  cases l with
  | nil => rfl
  | cons a l => obtain ⟨rfl,k⟩ := split_zero.mp h; rw [top,ite_eq_left k]

theorem top_ext (l k : List F) (h : H l = H k) : top l = top k := by
  induction l generalizing k with
  | nil => exact (top_zero _ (h.symm.trans (ext ev_nil))).symm
  | cons a l ih =>
    cases k with
    | nil => exact top_zero _ (h.trans (ext ev_nil))
    | cons b k =>
      obtain ⟨rfl,t⟩ := parts (p:=H l) (q:=H k) (a:=a) (b:=b) h
      rw [top,top,t,ih _ t]

def info (p : P F) := top p.ident.choose
theorem info_H (l : List F) : (H l).info = top l := top_ext _ _ (H l).ident.choose_spec.symm
theorem info_C (a : F) : (C a).info = (a,0) := by
  have h : C a = H [a] := ext (fun x => (Poly.eval_scalar (ringOps F) x a).symm)
  rw [h,info_H,top,ite_eq_left (show H ([]:List F) = 0 from ext ev_nil)]

theorem info_step (a : F) (p : P F) (h : p ≠ 0) :
    (C a + X*p).info = (p.info.1,p.info.2 + 1) := by
  obtain ⟨l,rfl⟩ := ident p
  rw [← H_cons,info_H,info_H,top,ite_eq_right h]

theorem info_zero (p : P F) : p.info.1 = 0 ↔ p = 0 := by
  constructor
  · induction p using horner with
    | base => exact fun _ => rfl
    | step a p ih =>
      by_cases h : p = 0
      · subst p
        rw [show C a + X*0 = C a by apply ext; intro; simp only [val_add,val_mul,val_zero]; grind,info_C]
        intro t; change a = 0 at t; subst a; rfl
      · rw [info_step _ _ h]; intro t; exact absurd (ih t) h
  · rintro rfl; change (C (0:F)).info.1 = 0; rw [info_C]

def algebra (F : Type) [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] : Algebra (ops F) (P F) where
  toRing := ringOps F
  C := C
  X := X
  value x p := p x
  value_C x a := rfl
  value_X x := rfl
  value_add _ _ _ := rfl
  value_mul _ _ _ := rfl
  ext _ _ := ext
  D := D
  D_const a := by simp only [D_const,ops,Lean.Grind.Ring.intCast_zero]; rfl
  D_step := D_step
  degree p := p.info.2
  lc p := p.info.1
  lc_zero p := by simp only [ops,Lean.Grind.Ring.intCast_zero]; exact info_zero p
  degree_const a := by rw [info_C]
  lc_const a := by rw [info_C]
  degree_step a p h := by
    simp only [ops,Lean.Grind.Ring.intCast_zero] at h
    rw [info_step _ _ h]
  lc_step a p h := by
    simp only [ops,Lean.Grind.Ring.intCast_zero] at h
    rw [info_step _ _ h]

end P
end EH26.Sweep.Scalar.Field.Uni
