module

public import EH26.Basis49Defs
public import EH26.Seed48Entries

/-! Finite linear combinations over a cut field. Exchange is stated
relative to a list L of generators already selected. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Cells.Fiber Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {A : F → Prop} {Y γ : List F} {x y : F}

inductive Comb (A : F → Prop) (Y : List F) : F → Prop
  | zero : Comb A Y 0
  | gen {x : _} : x ∈ Y → Comb A Y x
  | add {x y : _} : Comb A Y x → Comb A Y y → Comb A Y (x+y)
  | scale {a x} : A a → Comb A Y x → Comb A Y (a*x)

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Comb.replace (p : Comb A Y x) (h : ∀ y ∈ Y, Comb A γ y) : Comb A γ x := by
  induction p with
  | zero => exact .zero
  | gen m => exact h _ m
  | add _ _ u v => exact .add u v
  | scale k _ u => exact .scale k u

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Comb.mono (p : Comb A Y x) (h : Y ⊆ γ) : Comb A γ x :=
  p.replace fun _ m => .gen (h m)

variable (h : Closed A)
include h

theorem inv_mem (a : F) (ha : A a) (nz : a ≠ 0) : A a⁻¹ :=
  Seed48.solved h (Seed48.one h) ha nz (Field.inv_mul_cancel nz).symm

theorem Comb.decomp (p : Comb A (y::Y) x) :
    ∃ a b, A a ∧ Comb A Y b ∧ x = a*y + b := by
  induction p with
  | zero => exact ⟨0,0,Seed48.zero h,.zero,by grind⟩
  | gen m =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨1,0,Seed48.one h,.zero,by grind⟩
    exact ⟨0,_,Seed48.zero h,.gen m,by grind⟩
  | add _ _ u v =>
    obtain ⟨a,b,ha,hb,rfl⟩ := u
    obtain ⟨c,d,hc,hd,rfl⟩ := v
    exact ⟨a+c,b+d,h.add _ _ ha hc,.add hb hd,by grind⟩
  | @scale c _ k _ u =>
    obtain ⟨a,b,ha,hb,rfl⟩ := u
    exact ⟨c*a,c*b,h.mul _ _ k ha,.scale k hb,by grind⟩

theorem Comb.sub (p : Comb A Y x) (q : Comb A Y y) : Comb A Y (x-y) := by
  rw [show x-y = x + (0-1)*y by grind]
  exact .add p (.scale (Seed48.sub h (Seed48.zero h) (Seed48.one h)) q)

theorem exchange {L : List F} (p : Comb A (Y ++ L) x) (out : ¬Comb A L x) :
    ∃ T : List F, T.length + 1 = Y.length ∧ ∀ y ∈ Y, Comb A (T ++ x::L) y := by
  induction Y with
  | nil => exact False.elim (out p)
  | cons y Y ih =>
    obtain ⟨a,b,ha,hb,e⟩ := Comb.decomp h p
    by_cases z : a = 0
    · rw [z,Semiring.zero_mul,AddCommMonoid.zero_add] at e
      obtain ⟨T,t,m⟩ := ih (e.symm ▸ hb)
      refine ⟨y::T,by simp [t],?_⟩
      intro u mu
      rcases List.mem_cons.mp mu with rfl|mu
      · exact .gen List.mem_cons_self
      exact (m _ mu).mono (List.subset_cons_of_subset _ (List.Subset.refl _))
    refine ⟨Y,rfl,?_⟩
    have X : Comb A (Y ++ x::L) x := .gen (by simp)
    have B : Comb A (Y ++ x::L) b := hb.mono (by
      intro u mu
      exact List.mem_append.mpr ((List.mem_append.mp mu).imp_right (List.mem_cons_of_mem _)))
    have eq : a⁻¹ * (x-b) = y := by
      rw [e,show a*y+b-b = a*y by grind,← Semiring.mul_assoc,
        Field.inv_mul_cancel z,Semiring.one_mul]
    intro u mu
    rcases List.mem_cons.mp mu with rfl|mu
    · exact eq ▸ Comb.scale (inv_mem h a ha z) (Comb.sub h X B)
    exact .gen (List.mem_append_left _ mu)

end EH26.Frame.Basis49
