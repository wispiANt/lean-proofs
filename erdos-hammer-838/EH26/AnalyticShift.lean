module

public import EH26.AnalyticTransport

/-! Tangent comparison for each displaced position, with an
arbitrary dyadic cutoff for the lost mass. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)
open EH25.Opt (cap)
open Cells.Grid (loglog)
variable {k d t i : Nat} {F : Frame k d} {P : Posterior F}
open Slack.Construction (Assignment)
variable {δ : R} {T : Nat} {B : Assignment P (P.Separated t i)}
namespace Transport
variable (D : Transport B T δ) (A : Layout P T i)

theorem pushConst {j x} (hj : j ∈ B.ids) (hx : x ∈ B.path j) (c : R) :
    D.push j x (fun _ => c) = c * D.push j x (fun _ => 1) := by
  rw [← D.scale j hj x hx, show (fun _ : Point => c * 1) = (fun _ => c) by funext; grind]

theorem retained {j x} (hj : j ∈ B.ids) (hx : x ∈ B.path j)
    {p : R} (h : UnitWidth p) :
    p*L p*D.push j x (fun _ => 1) + p*D.push j x (fun _ => 1) ≤
      p*D.push j x (fun y => L (cell A y)) + D.push j x (cell A) := by
  have m := D.mono j hj x hx (fun _ => p*L p + p)
    (fun y => p * L (cell A y) + cell A y) (fun y hy => by
      have := tangent h (show UnitWidth (cell A y) from Analytic.unit A.windows hy)
      grind)
  rw [D.pushConst hj hx,D.add j hj x hx,D.scale j hj x hx] at m
  grind

theorem pointwise {j x} (hj : j ∈ B.ids) (hx : x ∈ B.path j) (n : Nat) :
    let p := label B.W x
    p * L p ≤ p * D.push j x (fun y => L (cell A y)) +
      (D.push j x (cell A) - p) +
      (R.rat (n:Rat)+1)*(p*(1-D.push j x (fun _ => 1))) + R.rat ((1/2:Rat)^n) := by
  have h : UnitWidth (label B.W x) := Analytic.unit B.W (B.legal _ hj hx)
  have u := D.retained A hj hx h
  have w := D.unit _ hj _ hx
  have z : 0 ≤ D.push j x (fun _ => 1) := by
    have s := D.mono j hj x hx (fun _ => 0) (fun _ => 1) (fun _ _ => by grind)
    rw [D.pushConst hj hx 0] at s
    grind
  have c := mul_le_mul_of_nonneg_right (tail h n)
    (show 0 ≤ 1-D.push j x (fun _ => 1) by grind)
  have b := nnProd (castLe (Rat.pow_nonneg (n:=n) (show (0:Rat) ≤ 1/2 by decide +kernel))) z
  dsimp only
  grind

def cost (j : Nat) := sumR (B.path j) (fun x => label B.W x * D.push j x (fun y => L (cell A y)))
def lost (j : Nat) := sumR (B.path j) (fun x => label B.W x * (1-D.push j x (fun _ => 1)))

theorem path {j} (hj : j ∈ B.ids) (n : Nat) :
    entropy (B.path j) (label B.W) (label B.W) ≤ D.cost A j +
      (R.rat (n:Rat)+1)*D.lost j + R.rat (cap k:Rat) * R.rat ((1/2:Rat)^n) := by
  have h := leSum (l:=B.path j) (f:=fun x => label B.W x * L (label B.W x))
    (g:=fun x => label B.W x * D.push j x (fun y => L (cell A y)) +
      (D.push j x (cell A) - label B.W x) +
      (R.rat (n:Rat)+1)*(label B.W x*(1-D.push j x (fun _ => 1))) + R.rat ((1/2:Rat)^n))
    (fun _ hx => D.pointwise A hj hx n)
  rw [sadd,sadd,sadd,subSum,smul,constSum] at h
  have u : sumR (B.path j) (label B.W) = 1 := B.width_one hj
  rw [u] at h
  have len := P.length_bound A.active (B.legal j hj) ((B.order j hj).imp fun v => v.1)
  have := mul_le_mul_of_nonneg_right (castLe (Rat.natCast_le_natCast.mpr len))
    (castLe (Rat.pow_nonneg (n:=n) (show (0:Rat) ≤ 1/2 by decide +kernel)))
  have := D.fits j hj A
  unfold entropy cost lost
  grind

include D in
theorem shift (n : Nat) : labelRate B.W ≤ cellRate A + (R.rat (n:Rat)+1)*δ +
      R.rat (cap k:Rat) * R.rat ((1/2:Rat)^n) := by
  let E := R.rat (cap k:Rat) * R.rat ((1/2:Rat)^n)
  let m := R.rat (n:Rat)+1
  have z : labelRate B.W = sumR B.ids (fun j => B.q j *
      entropy (B.path j) (label B.W) (label B.W)) :=
    (B.mean (fun x => L (label B.W x))).symm
  have h : labelRate B.W ≤ sumR B.ids (fun j =>
      B.q j * D.cost A j + m*(B.q j * D.lost j) + B.q j * E) := by
    rw [z]
    apply leSum
    intro j hj
    have := mul_le_mul_of_nonneg_left (D.path A hj n) (show 0 ≤ B.q j by
      have := B.pos _ hj; grind)
    unfold m E
    grind
  rw [sadd,sadd,smul,sright,B.normal] at h
  have t : sumR B.ids (fun j => B.q j * D.cost A j) ≤ cellRate A :=
    D.dominated (fun y => L (cell A y)) (fun y hy => nn (Analytic.unit A.windows hy))
  have u : sumR B.ids (fun j => B.q j * D.lost j) ≤ δ := D.loss
  have := mul_le_mul_of_nonneg_left u (show 0 ≤ m by unfold m; have := castNN (a:=n); grind)
  change labelRate B.W ≤ cellRate A + m*δ + E
  grind

end Transport
end EH26.Analytic
