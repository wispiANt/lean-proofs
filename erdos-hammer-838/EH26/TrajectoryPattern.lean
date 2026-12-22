module

public import EH26.FramePattern
public import EH26.TrajectoryGraph

/-! Passage to the natural valuation and the deterministic leading-term
criterion. The coordinate graphs can use fixed exterior rows. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni EH26.Frame
open Std Lean.Grind
open scoped Classical

variable {X I A F J : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  {e : X → Env F} {f g : X → F}

namespace Graph

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem magnitude (h : Graph e f) : Graph e (fun x => Natural.mag (f x)) := by
  let z : X × F → F := Prod.snd
  let pos := Sentence.less (.int 0) (var 0)
  let yes := Sentence.equal (var 1) (var 0)
  let no := Sentence.equal (var 1) (.mul (.int (-1)) (var 0))
  have a := (h.pull (Prod.fst (β:=F))).weaken z
  obtain ⟨p,k⟩ := a.query
    (.both (.neg (.both pos (.neg yes))) (.neg (.both (.neg pos) (.neg no))))
  refine ⟨p,fun x y => ?_⟩
  have w := k (x,y)
  refine w.trans ?_
  simp [Natural.mag,no,pos,yes,Sentence.holds,var,Term.eval,adj,extend,z,ops,
    Lean.Grind.Ring.intCast_zero,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
  split <;> grind

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem monom {dim : J → Nat} {U : X → Columns F dim} {c : F}
    (u : ∀ r i, Graph e (fun x => U x r i)) (a : Graph e (fun _ => c))
    (k : Key dim) (rs : List J) : Graph e (fun x => monomial (U x) k c rs) := by
  induction rs with
  | nil => exact a
  | cons r rs ih => exact (u r (k r)).mul ih

end Graph

namespace Uniform

omit [OrderedRing F] in
theorem factor (h : Uniform e) (a : Graph e f) (b : Graph e g) (x y : X) (n : Nat) :
    f x ≤ n • g x ↔ f y ≤ n • g y := by
  have pair := (b.weaken f).preserve (a.preserve h)
  have k := pair x y (.neg (.less (.mul (.int n) (Graph.var 0)) (Graph.var 1)))
  change (¬ (ops F).int n * g x < f x) ↔ (¬ (ops F).int n * g y < f y) at k
  simp only [ops,Lean.Grind.Ring.intCast_natCast] at k
  rw [Semiring.nsmul_eq_natCast_mul,Semiring.nsmul_eq_natCast_mul]
  exact (Iff.symm Std.not_lt).trans (k.trans Std.not_lt)

omit [OrderedRing F] in
theorem bound (h : Uniform e) (a : Graph e f) (b : Graph e g) (x y : X) :
    Bounded (Natural.mag (f x)) (Natural.mag (g x)) ↔
      Bounded (Natural.mag (f y)) (Natural.mag (g y)) :=
  exists_congr fun n => h.factor a.magnitude b.magnitude x y n

theorem values (h : Uniform e) (a : Graph e f) (b : Graph e g)
    (nf : ∀ x, f x ≠ 0) (ng : ∀ x, g x ≠ 0) (x y : X) :
    Natural.val (f x) ≤ Natural.val (g x) ↔ Natural.val (f y) ≤ Natural.val (g y) :=
  (Natural.le_iff (nf x) (ng x)).trans
    ((h.bound a b x y).trans (Natural.le_iff (nf y) (ng y)).symm)

omit [OrderedRing F] in
theorem frame {dim : J → Nat} {U : X → Columns F dim} {c : Key dim → F}
    (h : Uniform e) (u : ∀ r i, Graph e (fun x => U x r i))
    (a : ∀ k, Graph e (fun _ => c k)) (rs : List J) :
    Natural.Uniform U rs c := by
  intro j k x y n q
  exact (h.factor (Graph.monom u (a j) j rs).magnitude (Graph.monom u (a k) k rs).magnitude
    x y n).mp q

end Uniform

end EH26.Trajectory
