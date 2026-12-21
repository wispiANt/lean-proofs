module

public import EH26.UniAlgebra

@[expose] public section

/-! Removing common linear factors and computing the simple pole
of the logarithmic derivative without a multiplicity library. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

theorem deflate {M : P F → Prop} (a : F)
    (unit : ∀ p : P F, p a ≠ 0 → M p)
    (step : ∀ p : P F, p ≠ 0 → M p → M (lin a * p))
    (p : P F) (hp : p ≠ 0) : M p := by
  obtain ⟨l,rfl⟩ := ident p
  suffices ∀ (n : Nat) (l : List F), l.length ≤ n → H l ≠ 0 → M (H l) from
    this _ l (Nat.le_refl _) hp
  intro n
  induction n with
  | zero =>
    intro l hl h
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l; exact absurd (ext ev_nil) h
  | succ n ih =>
    intro l hl h
    by_cases ha : H l a = 0
    · have e : H l = lin a * H (sec a l) := by
        apply ext; intro x
        rw [val_H] at ha
        rw [val_mul,val_lin,val_H,val_H,factor l x a,ha,AddCommMonoid.zero_add]
      have len : (sec a l).length ≤ n := by
        cases l with
        | nil => exact Nat.zero_le _
        | cons b l => rw [sec_len]; exact Nat.le_of_succ_le_succ hl
      have hn : H (sec a l) ≠ 0 := by
        intro t; apply h; rw [e,t]; apply ext; intro; simp only [val_mul,val_zero,Semiring.mul_zero]
      rw [e]; exact step _ hn (ih _ len hn)
    · exact unit _ ha

theorem factor_of_zero {p : P F} {a : F} (h : p a = 0) : p = lin a * slope a p := by
  apply ext; intro x
  rw [val_mul,val_lin,tangent a p x,h,AddCommMonoid.zero_add]

/-- Regularity of the quotient q/p at a. -/
def Reg (a : F) (p q : P F) : Prop := ∃ u v : P F, v a ≠ 0 ∧ p*u = q*v

theorem regular {a : F} {p : P F} (h : p a ≠ 0) (q : P F) : Reg a p q :=
  ⟨q,p,h,ext (fun x => CommSemiring.mul_comm (p x) (q x))⟩

theorem reduce (a : F) (p q : P F) (hp : p ≠ 0) :
    ∃ t u v : P F, p = t*u ∧ q = t*v ∧ (u a ≠ 0 ∨ v a ≠ 0) := by
  revert q
  refine deflate (M := fun p => ∀ q : P F, ∃ t u v : P F, p = t*u ∧ q = t*v ∧ (u a ≠ 0 ∨ v a ≠ 0)) a ?_ ?_ p hp
  · intro p h q
    refine ⟨C 1,p,q,?_,?_,.inl h⟩ <;> apply ext <;> intro <;> simp only [val_mul,val_C,Semiring.one_mul]
  · intro p _ ih q
    by_cases h : q a = 0
    · obtain ⟨t,u,v,hu,hv,w⟩ := ih (slope a q)
      refine ⟨lin a * t,u,v,?_,?_,w⟩
      · rw [hu]; apply ext; intro; simp only [val_mul]; grind
      · conv => lhs; rw [factor_of_zero h,hv]
        apply ext; intro; simp only [val_mul]; grind
    · refine ⟨C 1,lin a * p,q,?_,?_,.inr h⟩ <;> apply ext <;> intro <;> simp only [val_mul,val_C,Semiring.one_mul]

theorem reg_cancel {a : F} {p q t : P F} (ht : t ≠ 0) :
    Reg a (t*p) (t*q) ↔ Reg a p q := by
  have assoc (u v : P F) : t*u*v = t*(u*v) := by
    apply ext; intro; simp only [val_mul]; grind
  constructor
  · rintro ⟨u,v,h,e⟩
    rw [assoc,assoc] at e; exact ⟨u,v,h,cancel ht e⟩
  · rintro ⟨u,v,h,e⟩; exact ⟨u,v,h,by rw [assoc,assoc,e]⟩

theorem reg_at {a : F} {p q : P F} (e : Reg a p q) (hp : p a = 0) : q a = 0 := by
  obtain ⟨u,v,h,t⟩ := e
  have k : p a * u a = q a * v a := congrArg (fun f : P F => f a) t
  rw [hp,Semiring.zero_mul] at k
  exact (Lean.Grind.Field.of_mul_eq_zero k.symm).resolve_right h

theorem log_aux (a : F) (p : P F) (hp : p ≠ 0) :
    ∃ u v : P F, u a ≠ 0 ∧ 0 ≤ u a * v a ∧
      (∀ x, (x-a)*D p x * u x = p x * v x) ∧ (p a = 0 → 0 < u a * v a) := by
  refine deflate (M := fun p => ∃ u v : P F, u a ≠ 0 ∧ 0 ≤ u a * v a ∧ (∀ x, (x-a)*D p x * u x = p x * v x) ∧ (p a = 0 → 0 < u a * v a)) a ?_ ?_ p hp
  · intro p h
    refine ⟨p,lin a * D p,h,?_,?_,fun t => (h t).elim⟩
    · simp only [val_mul,val_lin]; grind
    · intro x; simp only [val_mul,val_lin]; grind
  · intro p _ ih
    obtain ⟨u,v,h,k,t,_⟩ := ih
    have pos : 0 < u a * (u a + v a) := by
      have sq : 0 < u a * u a := by
        by_cases w : 0 < u a
        · exact OrderedRing.mul_pos w w
        · have w' : u a < 0 := by grind
          exact OrderedRing.mul_pos_of_neg_of_neg w' w'
      rw [Semiring.left_distrib]; grind
    refine ⟨u,u+v,h,?_,?_,fun _ => pos⟩
    · simp only [val_add]; grind
    · intro x
      have := t x
      rw [D_lin,val_mul,val_lin,val_add]
      grind

theorem log_deriv {p : P F} {a : F} (hp : p ≠ 0) (ha : p a = 0) :
    ∃ u v : P F, 0 < u a * v a ∧
      (∀ x, (x-a)*D p x * u x = p x * v x) := by
  obtain ⟨u,v,_,_,e,h⟩ := log_aux a p hp
  exact ⟨u,v,h ha,e⟩

theorem reg_deriv {p : P F} {a : F} (hp : p ≠ 0) (ha : p a = 0) (q : P F) :
    Reg a p (D p * q) ↔ q a = 0 := by
  obtain ⟨u,v,pos,e⟩ := log_deriv hp ha
  have hu : u a ≠ 0 := by intro h; rw [h,Semiring.zero_mul] at pos; grind
  have hv : v a ≠ 0 := by intro h; rw [h,Semiring.mul_zero] at pos; grind
  constructor
  · rintro ⟨r,s,hs,t⟩
    have eq : v*q*s = lin a * u * r := by
      apply cancel hp
      apply ext; intro x
      have := e x
      have := congrArg (fun f : P F => f x) t
      simp only [val_mul,val_lin] at this ⊢
      grind
    have w := congrArg (fun f : P F => f a) eq
    simp only [val_mul,val_lin] at w
    have w' : v a * q a * s a = 0 := by grind
    exact (Lean.Grind.Field.of_mul_eq_zero ((Lean.Grind.Field.of_mul_eq_zero w').resolve_right hs)).resolve_left hv
  · intro h
    refine ⟨v * slope a q,u,hu,?_⟩
    conv => rhs; rw [factor_of_zero h]
    apply ext; intro x
    have := e x
    simp only [val_mul,val_lin]; grind

theorem D_ne {p : P F} {a : F} (hp : p ≠ 0) (ha : p a = 0) : D p ≠ 0 := by
  intro t
  have e : Reg a p (D p * C 1) := by
    refine ⟨0,C 1,Lean.Grind.Field.zero_ne_one.symm,?_⟩
    rw [t]; apply ext; intro; simp only [val_mul,val_zero]; grind
  exact Lean.Grind.Field.zero_ne_one ((reg_deriv hp ha _).mp e).symm

end P
end EH26.Sweep.Scalar.Field.Uni
