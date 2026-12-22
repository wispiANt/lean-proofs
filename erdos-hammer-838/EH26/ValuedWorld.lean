module

public import EH26.ValuedNames

/-! Indexed lookup records. A paired record contains both sets of
parameters, with scalar binders shared. Arity adds at a pairing. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
variable {A I : Type}

inductive Key (A : Type) where
  | base (a : A)
  | pair (n : Nat) (left right : Key A)

abbrev World (A I F G : Type) := Key A → List I → State F G

def zip {T : Type} (x y : Nat → T) (i : Nat) := if i%2 = 0 then x (i/2) else y (i/2)

def world (data : A → List I → State F G) : World A I F G
  | .base a, xs => data a xs
  | .pair n l r, xs =>
    let p := world data l (xs.take n)
    let q := world data r (xs.drop n)
    (zip p.1 q.1,zip p.2 q.2)

structure Depth where
  f : Nat
  g : Nat

def Depth.more (d : Depth) : Kind → Depth
  | .field => ⟨d.f+1,d.g⟩
  | .group => ⟨d.f,d.g+1⟩

def side (b : Bool) := if b then fun n : Nat => 2*n+1 else fun n => 2*n

def Maps (d : Depth) (b : Bool) (x y : State F G) :=
  Reads (lift d.f (side b)) x.1 y.1 ∧ Reads (lift d.g (side b)) x.2 y.2

def Good (d : Depth) (w : World A I F G) :=
  ∀ (l r : Key A) (xs ys : List I),
    let a := w (.pair xs.length l r) (xs ++ ys)
    Maps d false a (w l xs) ∧ Maps d true a (w r ys)

omit [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem world_good (data : A → List I → State F G) : Good ⟨0,0⟩ (world data) := by
  intro l r xs ys
  simp only [Maps,Reads,world,List.take_left,List.drop_left,lift,side,zip]
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩ <;>
    simp [show 2*i%2 = 0 by omega,
      show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]

variable {d : Depth} {w : World A I F G} {a b : State F G} {z : Bool}

theorem Maps.push (h : Maps d z a b) (k : Kind) (x : LineType F G k) :
    Maps (d.more k) z (pushVar a k x) (pushVar b k x) := by
  cases k
  · exact ⟨h.1.matrix (k:=1) (d:=1) (fun _ _ => x),h.2⟩
  · exact ⟨h.1,h.2.cons x⟩

noncomputable def pushWorld (w : World A I F G) (k : Kind) (x : LineType F G k) :
    World A I F G := fun i t => pushVar (w i t) k x

theorem Good.push (h : Good d w) (k : Kind) (x : LineType F G k) :
    Good (d.more k) (pushWorld w k x) :=
  fun l r xs ys => ⟨(h l r xs ys).1.push k x,(h l r xs ys).2.push k x⟩

def place (d : Depth) (z : Bool) := rename (lift d.f (side z)) (lift d.g (side z))

theorem line_eq (v : Valuation F G) (h : Maps d z a b) (k : Kind) (p : Formula) :
    onLine v a k (place (d.more k) z p) = onLine v b k p :=
  funext fun x => propext (rename_iff v (h.push k x).1 (h.push k x).2 p)

def together (d : Depth) (k : Kind) (s p : Formula) :=
  near k (place (d.more k) false s) (place (d.more k) true p)

theorem together_iff (v : Valuation F G) (h : Good d w)
    (l r : Key A) (xs ys : List I) (k : Kind) (s p : Formula) :
    eval v (w (.pair xs.length l r) (xs++ys)) (together d k s p) ↔
    Edge.Near (onLine v (w l xs) k s) (onLine v (w r ys) k p) := by
  rw [together,near_iff,line_eq v (h l r xs ys).1,line_eq v (h l r xs ys).2]

end Indexed
end EH26.Valued
