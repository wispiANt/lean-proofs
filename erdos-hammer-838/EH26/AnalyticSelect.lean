module

public import EH26.AnalyticScale

/-! Round cell costs down and label costs up before applying the
rational scale theorem. This transfers the conclusion one-sidedly. -/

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

open Param (density relative steps mismatch)

theorem selectStep {s w : R} {u v : Rat}
    (p : 0 ≤ s) (lo : R.rat u ≤ s) (hi : w ≤ R.rat v)
    (h : v ≤ (1+relative d)*u) :
    R.rat (scale d:Rat)*(w-s) ≤ 2*s := by
  have z : (scale d:Rat)*relative d = 1 := by
    rw [scale,Rat.natCast_pow,Rat.mul_comm,Param.relative]
    exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (Param.vpos d)))
  have t : (scale d:Rat)*(v-u) ≤ u := by
    have e := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=scale d))
    have := congrArg (fun y : Rat => y*u) z
    grind
  have a := castLe t
  rw [← R.mul_rat,← R.sub_rat] at a
  have := mul_le_mul_of_nonneg_left (show w-s ≤ R.rat v-R.rat u by grind)
    (castNN (a:=scale d))
  grind

theorem down (d : Nat) (x : R) :
    ∃ u : Rat, R.rat u ≤ x ∧ x ≤ R.rat u + error 1 d ∧
      (R.rat (density d) ≤ 3*x → density d/4 ≤ u) := by
  have p := errorPos d
  obtain ⟨q,h,l⟩ := R.dense (show x-error 1 d < x by grind)
  by_cases b : R.rat (density d) ≤ 3*x ∧ q < density d/4
  · have y := (R.lt_rat ..).mpr b.2
    have z : R.rat (density d/4) * 4 = R.rat (density d) := by
      change R.rat _ * R.rat 4 = _
      rw [R.mul_rat,Rat.div_mul_cancel (by decide)]
    have a : 0 < R.rat (density d) := (R.lt_rat ..).mpr (Param.density_pos d)
    exact ⟨density d/4,by grind,by grind,fun _ => Rat.le_refl⟩
  exact ⟨q,by grind,by grind,fun e => Rat.not_lt.mp (fun g => b ⟨e,g⟩)⟩

theorem up (d : Nat) (x : R) : ∃ v : Rat, x ≤ R.rat v ∧ R.rat v ≤ x+error 1 d := by
  have p := errorPos d
  obtain ⟨q,h,l⟩ := R.dense (show x < x+error 1 d by grind)
  exact ⟨q,by grind,by grind⟩

def Selection (b c d : Nat) := ∀ h f : Nat → R,
  (∀ j ≤ steps d, R.rat (density d) ≤ 3*h j ∧ h j ≤ R.rat (b:Rat)) →
  (∀ j < steps d, f j + 2*error 1 d ≤ h (j+1) + R.rat (mismatch c d)) →
    ∃ j < steps d, R.rat (scale d:Rat)*(f j - h j) ≤ 2*h j

theorem selection (b c : Nat) : Param.Eventually (Selection b c) := by
  apply (Param.dense_scale b c).map
  intro d select h f bounds comparison
  let u := fun j => (down d (h j)).choose
  let v := fun j => (up d (f j)).choose
  have a (j) : R.rat (u j) ≤ h j ∧ h j ≤ R.rat (u j) + error 1 d ∧
      (R.rat (density d) ≤ 3*h j → density d/4 ≤ u j) := (down d (h j)).choose_spec
  have z (j) : f j ≤ R.rat (v j) ∧ R.rat (v j) ≤ f j + error 1 d := (up d (f j)).choose_spec
  have r (j) (hj : j ≤ steps d) : density d/4 ≤ u j ∧ u j ≤ b := by
    refine ⟨(a j).2.2 (bounds j hj).1,Rat.not_lt.mp ?_⟩
    intro k
    have := (R.lt_rat ..).mpr k
    have := (a j).1
    have := (bounds j hj).2
    grind
  have w (j) (hj : j < steps d) : v j ≤ u (j+1) + mismatch c d := by
    apply Rat.not_lt.mp
    intro t
    have g := (R.lt_rat ..).mpr t
    rw [← R.add_rat] at g
    have := comparison j hj
    have := (z j).2
    have := (a (j+1)).2.1
    grind
  obtain ⟨j,hj,hc⟩ := select u v r w
  refine ⟨j,hj,selectStep ?_ (a j).1 (z j).1 hc⟩
  have := (bounds j (Nat.le_of_lt hj)).1
  have p : 0 < R.rat (density d) := (R.lt_rat ..).mpr (Param.density_pos d)
  grind

end EH26.Analytic
