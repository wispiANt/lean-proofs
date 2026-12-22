module

public import EH26.LayoutPacket

/-! Normalize transported rows by the original, unthinned source mass. Missing mass is the rejection probability. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

open Lean.Grind.OrderedRing
open Analytic (nnProd leSum subSum constSum mapSum label avg cell unit castLe invEq reduce)
open EH25.Opt (cap)
variable {k d t i T r : Nat} {F : Frame k d} {P : Posterior F}

variable {B : Assignment P (P.Separated t i)} {δ : R}

namespace Packet
variable (D : Packet B T δ)

def weight (e : Entry) := D.n * B.mass e

def action (e : Entry) (f : Point → R) := (D.weight e)⁻¹ *
  sumR D.zs (fun z => rat (bit (z.1 = e)) * f z.2)

theorem positive {e} (he : e ∈ B.pool) : 0 < D.weight e :=
  R.mul_pos D.pos (B.positive he)

theorem integral {e} (he : e ∈ B.pool) (f : Point → R) :
    D.weight e * D.action e f = sumR D.zs (fun z => rat (bit (z.1 = e)) * f z.2) := by
  unfold action
  have := invEq (D.positive he)
  grind

theorem mono_on {e} (he : e ∈ B.pool) (f g : Point → R)
    (h : ∀ z ∈ D.zs, z.1 = e → f z.2 ≤ g z.2) : D.action e f ≤ D.action e g := by
  apply Analytic.cancel (D.positive he)
  rw [D.integral he,D.integral he]
  apply leSum
  intro z hz
  by_cases q : z.1 = e
  · exact mul_le_mul_of_nonneg_left (h z hz q) (castLe (bit_nn _))
  rw [bit_no q,show rat 0 = 0 from rfl]
  grind

theorem add (e : Entry) (f g : Point → R) :
    D.action e (fun y => f y + g y) = D.action e f + D.action e g := by
  unfold action
  have dist (a b c : R) : a * (b+c) = a*b + a*c := by grind
  simp only [dist,sadd]

theorem scale (e : Entry) (a : R) (f : Point → R) :
    D.action e (fun y => a * f y) = a * D.action e f := by
  unfold action
  rw [← smul,← smul,← smul]
  exact seq_sum _ _ _ fun _ _ => by grind

theorem one {e} (he : e ∈ B.pool) : D.action e (fun _ => 1) ≤ 1 := by
  have u := D.input (fun a => rat (bit (a=e))) (fun _ _ => castLe (bit_nn _))
  have s : sumR B.pool (fun a => B.mass a * rat (bit (a=e))) = B.mass e := by
    rw [← isolate B.mass B.pool_nd he] -- only the target occurrence is desired
    apply seq_sum
    intro x hx
    rw [eq_comm (a:=x) (b:=e)]
    grind
  rw [s] at u
  apply Analytic.cancel (D.positive he)
  rw [D.integral he]
  have q (a : R) : a*1 = a := by grind
  simpa only [q,weight] using u

theorem account (f : Point → R) :
    D.n * B.test (fun e => D.action e f) = sumR D.zs (fun z => f z.2) := by
  rw [← B.grouped,← smul]
  have a (e : Entry) (he : e ∈ B.pool) : D.n * (B.mass e * D.action e f) =
      sumR D.zs (fun z => rat (bit (z.1 = e)) * f z.2) := by
    rw [← D.integral he]
    unfold weight
    grind
  rw [seq_sum _ _ _ a,swap]
  exact seq_sum _ _ _ fun z hz => isolate (fun _ => f z.2) B.pool_nd (D.start z hz)

theorem dominated (f : Point → R) (p : ∀ x ∈ P.xs, 0 ≤ f x) :
    B.test (fun e => D.action e f) ≤ avg P f := by
  apply Analytic.cancel D.pos
  rw [D.account]
  exact D.output f p

theorem loss : B.test (fun e => 1 - D.action e (fun _ => 1)) ≤ δ := by
  have h (x y : R) : x * (1 - y) = x - x * y := by grind
  apply Analytic.cancel D.pos
  rw [← B.grouped]
  simp only [h,subSum,B.sum_mass,B.grouped]
  have z := D.account (fun _ => 1)
  rw [constSum] at z
  have := D.lost
  grind

end Packet

end EH26.Slack.Construction
