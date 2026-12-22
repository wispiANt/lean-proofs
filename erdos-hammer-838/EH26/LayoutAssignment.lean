module

public import EH26.LayoutTiling

/-! A marked path law for each label order. Selecting a path, then a label by interval length, has exactly the original posterior. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {k d : Nat} {F : Frame k d} {P : Posterior F} {r : Point → Point → Prop}

structure Assignment (P : Posterior F) (r : Point → Point → Prop) where
  W : Windows P.xs r
  ids : List Nat
  nd : ids.Nodup
  path : Nat → List Point
  q : Nat → R
  pos : ∀ j ∈ ids, 0 < q j
  normal : sumR ids q = 1
  legal : ∀ j ∈ ids, path j ⊆ P.xs
  order : ∀ j ∈ ids, (path j).Pairwise r
  tight : ∀ j ∈ ids, Tiles W.l W.h (path j) 0 1
  visited : ∀ x ∈ P.xs, ∃ j ∈ ids, x ∈ path j
  balance : ∀ x ∈ P.xs, (W.h x - W.l x) *
    sumR ids (fun j => q j * rat (bit (x ∈ path j))) = rat (P.μ x)
  mean : ∀ f : Point → R,
    sumR ids (fun j => q j * sumR (path j) (fun x => (W.h x - W.l x) * f x)) =
      sumR P.xs (fun x => rat (P.μ x) * f x)

theorem assign (P : Posterior F) (o : ChainOrder P.xs r) : Nonempty (Assignment P r) := by
  obtain ⟨S⟩ := o.cover.solve o.order.nd o.sub o.simple P.pos P.normal
  obtain ⟨W,h⟩ := place o S.w S.pos (o.bound S)
  have width (x) : W.h x - W.l x = S.w x := by rw [h]; grind
  have legal (j) (hj : j ∈ S.support) := o.sub _ (S.member.mp hj).1
  have order (j) (hj : j ∈ S.support) := (o.paths (S.member.mp hj).1).2
  refine ⟨⟨W,S.support,S.nd,o.cover.path,S.q,fun _ hj => (S.member.mp hj).2,S.sum,
    legal,order,?_,fun _ hx => S.visited hx (P.pos _ hx),?_,?_⟩⟩
  · intro j hj
    apply (end_bound W S.w (fun _ _ => h _) (legal _ hj) (order _ hj)
      0 (by have := R.pos_one; grind) (fun _ m => W.lower _ (legal _ hj m))).2
    rw [S.tight o.order.nd o.simple o.sub P.normal hj]
    grind
  · intro x hx
    rw [width]
    exact S.exact_mass hx
  · intro f
    simp only [width]
    exact S.mean o.order.nd o.simple o.sub f

namespace Assignment
variable (A : Assignment P r)

theorem width_one {j} (hj : j ∈ A.ids) :
    sumR (A.path j) (fun x => A.W.h x - A.W.l x) = 1 := by
  rw [tile_sum (A.tight j hj)]
  grind

theorem same_end {x y} (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (e : ∀ z ∈ P.xs, r x z ↔ r y z) : A.W.h x = A.W.h y := by
  obtain ⟨i,hi,a⟩ := A.visited _ hx
  obtain ⟨j,hj,b⟩ := A.visited _ hy
  have := right_le A.W hy (fun z hz => (e z hz).mp)
    (A.legal _ hi) (A.order _ hi) (A.tight _ hi) a
  have := right_le A.W hx (fun z hz => (e z hz).mpr)
    (A.legal _ hj) (A.order _ hj) (A.tight _ hj) b
  grind

end Assignment

end EH26.Slack.Construction
