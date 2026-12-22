module

public import EH26.EnumContext

/-! A unary semialgebraic predicate is locally constant at any point
not definable over its coefficient parameters. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Tree
variable {C : List R} {x : R} {A : Type} {e : A → Env R} {u : A → R}

def Unary (C : List R) (p : R → Prop) :=
  ∀ {A : Type} (e : A → Env R), Gives e C → ∀ u, Fn e u → Rel e (fun a => p (u a))

theorem Fn.lower (h : Fn e u) (a : Rat) : Rel e (fun i => rat a < u i) := by
  apply ((Fn.int e a.num).lt (h.mul (Fn.int e a.den))).congr
  intro i; unfold cast; rw [← rat_num,mul_lt_den]

theorem Fn.upper (h : Fn e u) (a : Rat) : Rel e (fun i => u i < rat a) := by
  apply ((h.mul (Fn.int e a.den)).lt (Fn.int e a.num)).congr
  intro i; unfold cast; rw [← rat_num,mul_lt_den]

def special (e : Env R) (s : Term) := P.H (Poly.spec (ops R) e (Poly.collect (0,0) s))

theorem special_eq (e : Env R) (s : Term) (y : R) :
    special e s y = s.eval (ops R) (put e (0,0) y) :=
  Poly.collect_eval _ library.toRing _ _ _

theorem fixed_term (fresh : ¬Def C x) (s : Term) :
    P.Near false x (fun y => sign (s.eval (ops R) (fiber C y)) =
      sign (s.eval (ops R) (fiber C x))) := by
  let p := special (base C) s
  have k (y : R) : s.eval (ops R) (fiber C y) = p y := (special_eq ..).symm
  simp only [k]
  by_cases z : p = 0
  · obtain ⟨a,h⟩ := P.next false x
    exact ⟨a,h,fun _ _ _ => by rw [z]; rfl⟩
  have nz : p x ≠ 0 := by
    intro g; apply fresh
    obtain ⟨a,u,f⟩ := P.gap true x p.roots
    obtain ⟨b,v,l⟩ := P.gap false x p.roots
    obtain ⟨q,aq,qx⟩ := dense (show a < x from u)
    obtain ⟨r,xr,rb⟩ := dense (show x < b from v)
    intro A e c t h
    have m := Fn.atTerm (env:=fun i => fiber C (t i)) (Fn.fiber c h) s
    apply (((h.lower q).both (h.upper r)).both (m.eq (Fn.zero e))).congr
    intro i; rw [k]
    constructor
    · rintro ⟨⟨o,j⟩,w⟩
      have mem := (P.mem _ _).mpr ⟨z,w⟩
      rcases LinearOrder.trichotomy (t i) x with lt|eq|gt
      · exact (f _ mem lt (lt_trans aq o)).elim
      · exact eq
      · exact (l _ mem gt (lt_trans j rb)).elim
    · intro t; rw [t]; exact ⟨⟨qx,xr⟩,g⟩
  exact (P.near_unit ivt false nz).mono (fun _ w => P.sign_eq w)

def atoms : Tree Bool → List Term
  | .leaf _ => []
  | .ask s f => s :: (atoms (f .neg) ++ atoms (f .zero) ++ atoms (f .pos))

theorem fixed_tree {e : Env R} (x : R) (t : Tree Bool)
    (h : ∀ s ∈ atoms t, P.Near false x (fun y =>
      sign (s.eval (ops R) (put e (0,0) y)) = sign (s.eval (ops R) (put e (0,0) x)))) :
    P.Near false x (fun y => run library.laws.toGround (put e (0,0) y) t =
      run library.laws.toGround (put e (0,0) x) t) := by
  induction t with
  | leaf v =>
    obtain ⟨y,m⟩ := P.next false x
    exact ⟨y,m,fun _ _ _ => rfl⟩
  | ask a f ih =>
    have sub (d : Sign) : ∀ s ∈ atoms (f d), s ∈ atoms (.ask a f) := by
      intro s u; cases d <;> simp [atoms,u]
    apply ((h a List.mem_cons_self).and
      (ih (sign (a.eval (ops R) (put e (0,0) x))) (fun s v => h _ (sub _ _ v)))).mono
    intro y hy
    rw [run_ask,run_ask]
    change run library.laws.toGround _ (f (sign _)) = run library.laws.toGround _ (f (sign _))
    rw [hy.1]; exact hy.2

theorem generic {p : R → Prop} (h : Unary C p) (f : ¬Def C x) (u : p x) :
    P.Near false x p := by
  obtain ⟨s,g⟩ := h (fiber C) (provided C id) id (Fn.var _ 0 0 0)
  have e (y : R) := (compile_iff library.laws (fiber C y) s).trans (g y)
  exact (fixed_tree (e:=base C) x (compile s) (fun t _ => fixed_term f t)).mono
    (fun y w => (e y).mp (w.trans ((e x).mpr u)))

end EH26.Sweep.Scalar.Field.Uni.R.Enum
