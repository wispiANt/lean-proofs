module

public import EH26.ValuedRows

/-! A finite table interface. No operations in a valued field or group
are used in the executable comparison program itself. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

variable {A : Type}

inductive Menu (A : Type) where
  | leaf (a : A)
  | signAt (t : Term) (f : Sign → Menu A)
  | query (p : Row) (y n : Menu A)

namespace Menu

def run (s : Term → Sign) (c : Row → Bool) : Menu A → A
  | .leaf a => a
  | .signAt t f => run s c (f (s t))
  | .query p y n => if c p then run s c y else run s c n

def rows : Menu A → List Row
  | .leaf _ => []
  | .signAt _ f => (f .neg).rows ++ (f .zero).rows ++ (f .pos).rows
  | .query p y n => p :: (y.rows ++ n.rows)

def ofTest (ts : List Term) : Test A → Menu A
  | .leaf a => .leaf a
  | .ask t f => .signAt t fun s => ofTest ts (f s)
  | .lt a y n => .query (a.row ts) (ofTest ts y) (ofTest ts n)

theorem congr (s r : Term → Sign) (c k : Row → Bool) (ts : List Term)
    (t : Test A) (a : ∀ x ∈ t.polys, s x = r x)
    (b : ∀ p ∈ (ofTest ts t).rows, c p = k p) :
    run s c (ofTest ts t) = run r k (ofTest ts t) := by
  induction t with
  | leaf => rfl
  | ask x f ih =>
    rw [ofTest,run,run,a x (by simp [Test.polys])]
    apply ih
    · exact fun _ h => a _ (Test.sub_ask _ _ _ h)
    · intro p h
      apply b
      cases e : r x <;> rw [e] at h <;> simp [ofTest,rows,h]
  | lt l y n hy hn =>
    rw [ofTest,run,run,b (l.row ts) (by simp [ofTest,rows])]
    split
    · exact hy (fun _ h => a _ (by simp [Test.polys,h])) (fun _ h => b _ (by simp [ofTest,rows,h]))
    exact hn (fun _ h => a _ (by simp [Test.polys,h])) (fun _ h => b _ (by simp [ofTest,rows,h]))

noncomputable def signs (e : Env F) (t : Term) := sign (t.eval (ops F) e)

noncomputable def answers (xs : List G) (p : Row) : Bool := decide (dot p xs < 0)

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem answers_eq {M : Type} [IntModule M] [LT M] {xs : List G} {ys : List M}
    (h : cone xs = cone ys) : answers xs = answers ys := by
  funext p
  have q := Iff.of_eq (congrFun h p)
  simp only [answers,decide_eq_decide]
  exact q

theorem run_eq (v : Valuation F G) (e : Env F) (ys : List G) (ts : List Term)
    (t : Test A) (a : t.polys ⊆ ts) :
    run (signs e) (answers (obs v e ts ++ ys)) (ofTest ts t) =
      Test.run v e (coordinate ys) t := by
  induction t with
  | leaf => rfl
  | ask x f ih => exact ih _ ((Test.sub_ask _ _ _).trans a)
  | lt l y n hy hn =>
    have sub : l.terms ⊆ ts := fun _ h => a (by simp [Test.polys,h])
    simp only [ofTest,run,answers,decide_eq_true_eq,Lin.dot_row v e ys ts l sub,Test.run]
    split
    · exact hy (fun _ h => a (by simp [Test.polys,h]))
    exact hn (fun _ h => a (by simp [Test.polys,h]))

end Menu

namespace Formula
open Menu

def observations (p : Formula) := p.reduce.polys

def menu (p : Formula) := ofTest p.observations p.reduce

theorem menu_iff (h : Laws v) (e : Env F) (xs : List G) (p : Formula) :
    run (signs e) (answers (obs v e p.observations ++ xs)) p.menu = true ↔
      p.holds v e (coordinate xs) := by
  rw [menu,observations,run_eq v e xs _ p.reduce (List.Subset.refl _),reduce_iff h]

theorem table_iff (h : Laws v) (e : Env F) (xs : List G) (p : Formula)
    (s : Term → Sign) (c : Row → Bool)
    (a : ∀ t ∈ p.observations, signs e t = s t)
    (b : ∀ r ∈ p.menu.rows, answers (obs v e p.observations ++ xs) r = c r) :
    run s c p.menu = true ↔ p.holds v e (coordinate xs) := by
  rw [← menu_iff h]
  exact Iff.of_eq <| congrArg (· = true) (Menu.congr _ _ _ _ _ p.reduce a b).symm

end Formula
end EH26.Valued
