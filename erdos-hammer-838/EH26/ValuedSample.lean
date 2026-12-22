module

public import EH26.ValuedRatios

/-! On a prescribed finite sample, each mixed inequality is exactly a
single pure sign tree with an auxiliary field parameter. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Variation
open Trajectory
open Natural (mag mag_pos)

theorem cmp_late (o : Onto v) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (g : G) :
    Late v g (fun r => mag (r*a) < mag b ↔ v.val a - v.val b + g < 0) := by
  by_cases t : v.val a - v.val b + g < 0
  · apply Late.all o
    rintro r ⟨pr,vr⟩
    have p : v.Small (mag (r*a)) (v.val (mag b)) := .inr (by
      rw [mag_eq,mag_eq,v.mul (Preorder.ne_of_gt pr) ha,vr]; grind)
    exact iff_of_true (v.smaller (mag_pos hb) p).2 t
  by_cases e : v.val b = g + v.val a
  · apply (Late.mul (mag_pos ha) (mag_pos hb) (g:=g) (v:=v)
      (by rw [mag_eq,mag_eq,e])).mono
    rintro r ⟨pr,_⟩ le
    rw [mag_mul pr]
    exact iff_of_false (Std.not_lt.mpr le) t
  apply Late.all o
  rintro r ⟨pr,vr⟩
  have z : r*a ≠ 0 := fun h => ha ((Lean.Grind.Field.of_mul_eq_zero h).resolve_left
    (Preorder.ne_of_gt pr))
  have h : v.Small (mag b) (v.val (mag (r*a))) := .inr (by
    rw [mag_eq,mag_eq,v.mul (Preorder.ne_of_gt pr) ha,vr]; grind)
  exact iff_of_false (Preorder.not_gt_of_lt (v.smaller (mag_pos z) h).2) t

def within (a b : Term) : Tree Bool :=
  .ask (.add b a) fun s => .ask (.add b (.mul (.int (-1)) a)) fun r =>
    .leaf (decide (s = r ∧ s ≠ .zero))

theorem within_iff (e : Env F) (a b : Term) :
    Tree.run (ringOps F).toGround e (within a b) = true ↔
      mag (a.eval (ops F) e) < mag (b.eval (ops F) e) := by
  have eq : (ops F).int (-1) = -1 := by
    simp only [ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
  simp only [within,Tree.run_ask,Tree.run_leaf,Term.eval,eq,decide_eq_true_eq]
  change sign (b.eval (ops F) e + a.eval (ops F) e) =
    sign (b.eval (ops F) e + -1 * a.eval (ops F) e) ∧ sign (b.eval (ops F) e + a.eval (ops F) e) ≠ .zero ↔ _
  generalize a.eval (ops F) e = x
  generalize b.eval (ops F) e = y
  rw [show -1*x = -x by grind]
  unfold mag sign
  by_cases px : 0 < x <;> by_cases py : 0 < y <;>
    simp only [px,py,ite_true,ite_false] <;> grind

def attach : Tree Pair → Tree Bool
  | .leaf p => within (.mul (.var 1 0 0) (shift 1 p.1)) (shift 1 p.2)
  | .ask a f => .ask (shift 1 a) fun s => attach (f s)

theorem attach_iff (e : Env F) (x r : F) (p : Tree Pair) :
    let q := Tree.run (ringOps F).toGround (adj e x) p
    Tree.run (ringOps F).toGround (adj (adj (adj e 0) r) x) (attach p) = true ↔
      mag (r*q.1.eval (ops F) (adj e x)) < mag (q.2.eval (ops F) (adj e x)) := by
  induction p with
  | leaf p =>
    simp only [attach,Tree.run_leaf,within_iff,Term.eval,shift_eq (agrees e x 0 r)]
    rfl
  | ask a f ih =>
    simp only [attach,Tree.run_ask,shift_eq (agrees e x 0 r)]
    exact ih _

theorem sample_iff (o : Onto v) (e : Env F) (u : Nat → G) (l : Lin) (x : F) :
    Late v (offset u l) fun r =>
      Tree.run (ringOps F).toGround (adj (adj (adj e 0) r) x) (attach (ratio l)) = true ↔
      l.eval v (adj e x) u < 0 := by
  obtain ⟨a,b,k⟩ := ratio_eq v (adj e x) u l
  apply (cmp_late o a b (offset u l)).mono
  intro r _ z
  rw [k,show l.eval v (adj e x) u - offset u l + offset u l = l.eval v (adj e x) u by grind] at z
  exact (attach_iff e x r _).trans z

theorem Late_finite {X : Type} (o : Onto v) {P : X → F → Prop} {g : G}
    (h : ∀ x, Late v g (P x)) (xs : List X) :
    Late v g fun r => ∀ x ∈ xs, P x r := by
  induction xs with
  | nil => exact .all o fun _ _ _ t => False.elim (by contradiction)
  | cons x xs ih =>
    apply ((h x).and ih).mono
    intro r _ q
    exact List.forall_mem_cons.mpr q

theorem inequality (h : Laws v) (e : Env F) (u : Nat → G) (l : Lin) :
    Limited (treeWeight (attach (ratio l))) (fun x => l.eval v (adj e x) u < 0) := by
  intro xs
  obtain ⟨r,_,b⟩ := (Late_finite h.onto (sample_iff h.onto e u l) xs).get
  obtain ⟨m,a⟩ := tree h.ivt (adj (adj e 0) r) (attach (ratio l)) xs
  refine ⟨m,a.mono,a.bound,?_⟩
  intro x k y w eq
  exact propext ((b x k).symm.trans ((Iff.of_eq (congrArg (· = true) (a.same x k y w eq))).trans
    (b y w)))

end Variation
end EH26.Valued
