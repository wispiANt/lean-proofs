module

public import EH26.UniSide

@[expose] public section

/-! A local Cauchy index. A removable singularity contributes zero,
as does a pole with the same sign on both sides. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

theorem reg_add (a : F) (p q r : P F) : Reg a p (q+p*r) ↔ Reg a p q := by
  constructor
  · rintro ⟨u,v,h,e⟩
    refine ⟨u + -(r*v),v,h,?_⟩
    apply ext; intro x
    have := congrArg (fun f : P F => f x) e
    simp only [val_add,val_mul,val_neg] at this ⊢; grind
  · rintro ⟨u,v,h,e⟩
    refine ⟨u + r*v,v,h,?_⟩
    apply ext; intro x
    have := congrArg (fun f : P F => f x) e
    simp only [val_add,val_mul] at this ⊢; grind

theorem reg_scale (a c : F) (p q : P F) (hc : c ≠ 0) :
    Reg a p (C c * q) ↔ Reg a p q := by
  constructor
  · rintro ⟨u,v,h,e⟩
    refine ⟨u,C c * v,?_,?_⟩
    · exact fun t => h ((Lean.Grind.Field.of_mul_eq_zero (a:=c) (b:=v a) t).resolve_left hc)
    · apply ext; intro x
      have := congrArg (fun f : P F => f x) e
      simp only [val_mul,val_C] at this ⊢; grind
  · rintro ⟨u,v,h,e⟩
    refine ⟨C c * u,v,h,?_⟩
    apply ext; intro x
    have := congrArg (fun f : P F => f x) e
    simp only [val_mul,val_C] at this ⊢; grind

theorem reg_zero (a : F) (p : P F) : Reg a p 0 :=
  ⟨0,C 1,Lean.Grind.Field.zero_ne_one.symm,by
    apply ext; intro; simp only [val_mul,val_zero]; grind⟩

variable (iv : IVT F)
include iv

def delta (a : F) (p q : P F) :=
  side iv false a (p*q) - side iv true a (p*q)

def contribution (a : F) (p q : P F) : Int :=
  if Reg a p q then 0 else delta iv a p q / 2

theorem side_const (b : Bool) (a c : F) : side iv b a (C c) = sg c := by
  obtain ⟨_,_,h⟩ := (side_spec iv b a (C c)).some
  exact h.symm

theorem side_zero (b : Bool) (a : F) : side iv b a 0 = 0 :=
  (side_const iv b a 0).trans ((sg_eq _).mpr rfl)

theorem side_nonzero (b : Bool) (a : F) {p : P F} (hp : p ≠ 0) :
    side iv b a p = 1 ∨ side iv b a p = -1 := by
  have h := side_sq iv b a hp
  obtain ⟨x,_,e⟩ := (side_spec iv b a p).some
  unfold sg at e; cases w : sign (p x) <;> rw [w] at e <;> grind [Sign.val]

theorem delta_even (a : F) (p q : P F) : delta iv a p q / 2 * 2 = delta iv a p q := by
  unfold delta
  by_cases h : p*q = 0
  · rw [h,side_zero iv,side_zero iv]; decide
  · have := side_nonzero iv true a h
    have := side_nonzero iv false a h
    omega

theorem delta_reduce (a : F) {t : P F} (u v : P F) (ht : t ≠ 0) :
    delta iv a (t*u) (t*v) = delta iv a u v := by
  have k (b : Bool) : side iv b a (t*u*(t*v)) = side iv b a (u*v) := by
    have := side_sq iv b a ht
    simp only [side_mul iv]; grind
  rw [delta,delta,k,k]

omit iv in
theorem nonzero_factor {t u : P F} (h : t*u ≠ 0) : t ≠ 0 := by
  intro e; apply h; rw [e]; apply ext; intro; simp only [val_mul,val_zero]; grind

theorem add_multiple (a : F) (p q r : P F) (hp : p ≠ 0) :
    contribution iv a p (q+p*r) = contribution iv a p q := by
  rw [contribution,contribution,reg_add]
  split
  · rfl
  rename_i h
  obtain ⟨t,u,v,rfl,rfl,w⟩ := reduce a p q hp
  have ht := nonzero_factor hp
  have hn := mt (reg_cancel ht).mpr h
  have hu : u a = 0 := Classical.byContradiction (fun e => hn (regular e v))
  have hv := w.resolve_left (fun e => e hu)
  have k (b : Bool) : side iv b a (t*v+t*u*r) = side iv b a (t*v) := by
    have m : (v+u*r) a = v a := by simp only [val_add,val_mul,hu]; grind
    rw [show t*v+t*u*r = t*(v+u*r) by apply ext; intro; simp only [val_add,val_mul]; grind,
      side_mul iv,side_mul iv,side_unit iv b (p:=v+u*r) (by rwa [m]),side_unit iv b hv,m]
  simp only [delta,side_mul iv false a (t*u) (t*v+t*u*r),
    side_mul iv true a (t*u) (t*v+t*u*r),k,side_mul iv false a (t*u) (t*v),
    side_mul iv true a (t*u) (t*v)]

theorem scale (a c : F) (p q : P F) :
    contribution iv a p (C c * q) = sg c * contribution iv a p q := by
  by_cases hc : c = 0
  · subst c
    rw [show C 0*q = 0 by apply ext; intro; simp only [val_C,val_mul,val_zero]; grind,
      contribution,ite_eq_left (reg_zero _ _),(sg_eq (0:F)).mpr rfl,Int.zero_mul]
  rw [contribution,contribution,reg_scale _ _ _ _ hc]
  split
  · rw [Int.mul_zero]
  have e : delta iv a p (C c * q) = sg c * delta iv a p q := by
    simp only [delta,side_mul iv,side_const iv]; grind
  have h := delta_even iv a p q
  have h' := delta_even iv a p (C c * q)
  grind

theorem swap_local (a : F) (p q : P F) (hp : p ≠ 0) :
    contribution iv a p q + contribution iv a q p = delta iv a p q / 2 := by
  have eq : delta iv a q p = delta iv a p q := by
    simp only [delta,side_mul iv]; grind
  rw [contribution,contribution,eq]
  obtain ⟨t,u,v,rfl,rfl,w⟩ := reduce a p q hp
  have ht := nonzero_factor hp
  rw [reg_cancel ht,reg_cancel ht,delta_reduce iv _ _ _ ht]
  by_cases hu : u a = 0
  · have hv := w.resolve_left (fun e => e hu)
    rw [ite_eq_right (fun h => hv (reg_at h hu)),ite_eq_left (regular hv _),Int.add_zero]
  rw [ite_eq_left (regular hu _),Int.zero_add]
  split
  · rename_i h
    have hv : v a ≠ 0 := fun e => hu (reg_at h e)
    simp only [delta,side_mul iv,side_unit iv _ hu,side_unit iv _ hv,Int.sub_self]; decide
  · rfl

theorem log_side {p : P F} {a : F} (hp : p ≠ 0) (ha : p a = 0) (b : Bool) :
    side iv b a (p * D p) = if b then -1 else 1 := by
  obtain ⟨u,v,pos,e⟩ := log_deriv hp ha
  have w : lin a * D p * u = p * v := by
    apply ext; intro x; rw [val_mul,val_mul,val_lin,val_mul,e]
  have k : side iv b a (u*v) = 1 :=
    (side_unit iv b (p:=u*v) (x:=a) (show u a * v a ≠ 0 by grind)).trans (sg_pos pos)
  have t := congrArg (side iv b a) w
  have := side_sq iv b a hp
  have := side_sq iv b a (p:=u) (by
    intro h; rw [h,val_zero,Semiring.zero_mul] at pos; grind)
  have := side_sq iv b a (lin_ne a)
  rw [← side_lin iv b a]
  simp only [side_mul iv] at t k ⊢
  grind

theorem query_local {p : P F} {a : F} (hp : p ≠ 0) (ha : p a = 0) (q : P F) :
    contribution iv a p (D p * q) = sg (q a) := by
  rw [contribution,reg_deriv hp ha]
  split
  · rename_i h; exact ((sg_eq _).mpr h).symm
  · rename_i h
    have e : p*(D p*q) = p*D p*q := by apply ext; intro; simp only [val_mul]; grind
    rw [delta,e,side_mul iv false,side_mul iv true,log_side iv hp ha,log_side iv hp ha,
      side_unit iv _ h,side_unit iv _ h]
    simp; omega

end P
end EH26.Sweep.Scalar.Field.Uni
