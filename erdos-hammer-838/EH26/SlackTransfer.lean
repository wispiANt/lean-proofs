module

public import EH26.SlackOmit

/-! Density and atom estimates for the initial generic law and
the eventual rational law used on the successful branch. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


variable {z : Point} {a b : Rat}

structure Lift (P Q : Posterior F) (z : Point) : Prop where
  member : z ∈ P.xs
  support : Q.xs = P.xs.filter (fun x => decide (x ≠ z))
  compare : ∀ x ∈ Q.xs, P.μ x ≤ Q.μ x ∧ 3*Q.μ x ≤ 4*P.μ x

theorem Prep.lift (H : Prep P Q z a b) (l : 3 ≤ 4*a) : Lift P Q z := by
  refine ⟨H.member,H.support,?_⟩
  intro x hx
  have := Rat.mul_le_mul_of_nonneg_right H.unit (Rat.le_of_lt (Q.pos x hx))
  have := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt (Q.pos x hx))
  have := H.range x hx
  grind

theorem Room.lift (H : Room P Q z a b) : Lift P Q z := by
  refine ⟨H.member,H.support,?_⟩
  intro x hx
  have := Rat.mul_le_mul_of_nonneg_right H.unit (Rat.le_of_lt (Q.pos x hx))
  have := Rat.mul_le_mul_of_nonneg_right H.large (Rat.le_of_lt (Q.pos x hx))
  have := H.strict x hx
  grind

theorem Lift.avg (H : Lift P Q z) {f : Point → Rat} (w : ∀ x, 0 ≤ f x)
    (b : f z ≤ 1) : P.avg f ≤ Q.avg f + P.μ z := by
  have e : total Q.xs (fun x => P.μ x * f x) + P.μ z * f z = P.avg f := by
    rw [H.support]
    exact split_sum H.member _
  have t : total Q.xs (fun x => P.μ x * f x) ≤ Q.avg f :=
    total_le _ _ _ fun x hx => Rat.mul_le_mul_of_nonneg_right (H.compare x hx).1 (w x)
  have := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (P.pos _ H.member))
  grind

theorem Lift.density (H : Lift P Q z) (i : Nat) : P.density i ≤ Q.density i + 2*P.μ z := by
  have b : P.density i ≤ Q.avg (fun x => P.degree x i) + P.μ z :=
    H.avg (fun x => P.degree_nn x i) (P.bound fun _ _ => bit_le _)
  have t : Q.avg (fun x => P.degree x i) ≤ Q.avg (fun x => Q.degree x i + P.μ z) :=
    Q.mono fun x _ => H.avg (fun _ => bit_nn _) (bit_le _)
  rw [Q.add,Q.const] at t
  unfold Posterior.density at *
  grind

theorem Lift.light (H : Lift P Q z) (h : Light P) : ∀ x ∈ Q.xs, 3*Q.μ x ≤ 4*limit k d := by
  intro x hx
  have u := H.compare x hx
  have := h x (List.mem_filter.mp (H.support ▸ hx)).1
  grind

theorem Room.prepare (H : Room P Q z a b) {A : Layout Q t i}
    {B : Windows Q.xs (Q.Separated t i)} {n : Nat} (v : A.Ready B n)
    (l : ∀ x ∈ Q.xs, a * A.mass n x < P.μ x ∧ P.μ x < b * A.mass n x) :
    Prep P (Layout.posterior v) z a b := by
  refine ⟨H.member,H.support,?_,by have := H.large; grind,H.unit,
    fun x hx => ⟨Rat.le_of_lt (l x hx).1,Rat.le_of_lt (l x hx).2⟩⟩
  intro x hx
  have e : total A.ids (fun j => A.prob n j * bit (x ∈ A.path j)) =
      total A.ids (fun _ => 0) := by
    apply total_eq
    intro j hj
    rw [bit_no (show x ∉ A.path j from fun m => hx (A.legal _ hj m)),Rat.mul_zero]
  change A.mass n x = 0
  rw [Layout.mass,e,total_const,Rat.mul_zero,Rat.mul_zero]

end EH26.Slack
