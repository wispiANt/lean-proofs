module

public import EH26.AnalyticResult

/-! A fixed provider can also be used at every level. Use a larger
constant over the finitely many levels preceding the scale estimate. -/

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

open Slack.Construction (layout labels)
variable (A : Layout P t i) (B : Windows P.xs (P.Separated t i))

theorem missedBounds {x} (hx : x ∈ P.xs) : 0 ≤ A.missedR B x ∧ A.missedR B x ≤ cell A x := by
  have := A.pos x hx
  change 0 ≤ A.missedR B x ∧
    A.missedR B x ≤ A.hi (P.square t i x) - A.lo (P.square t i x)
  unfold Layout.missedR
  dsimp only
  split <;> split <;> split <;> grind

theorem flagBounds : 0 ≤ A.flagR B ∧ A.flagR B ≤ 1 := by
  have eq : A.flagR B = sumR A.ids (fun j => wt A j * sumR (A.path j) (A.missedR B)) :=
    contrib A (A.missedR B)
  rw [eq]
  constructor
  · exact snn _ _ fun j hj => nnProd (wtNN A hj)
      (snn _ _ fun x hx => (missedBounds A B (A.legal _ hj hx)).1)
  rw [← wtSum A]
  apply leSum
  intro j hj
  have h : sumR (A.path j) (A.missedR B) ≤ sumR (A.path j) (cell A) :=
    leSum fun x hx => (missedBounds A B (A.legal _ hj hx)).2
  have w : sumR (A.path j) (cell A) = 1-0 := tilesSum (pathTile A hj)
  have := mul_le_mul_of_nonneg_left h (wtNN A hj)
  rw [w] at this
  grind

theorem raisePlans {C D : Nat} (h : RealPlans F C) (le : C ≤ D) : RealPlans F D := by
  intro Q i hi l r u
  obtain ⟨t,ht,A,B,j,c⟩ := h Q i hi l r u
  refine ⟨t,ht,A,B,j,?_⟩
  have f := nnProd (flagBounds A B).1 (show 0 ≤ factor d by have := factorLarge d; grind)
  change A.flagR B * factor d < R.rat (C:Rat) * A.infoR j at c
  have n : 0 ≤ A.infoR j := by
    by_cases b : 0 ≤ A.infoR j
    · exact b
    have := mul_le_mul_of_nonneg_left (show A.infoR j ≤ 0 by grind) (castNN (a:=C))
    grind
  have := mul_le_mul_of_nonneg_right (castLe (Rat.natCast_le_natCast.mpr le)) n
  change A.flagR B * factor d < _
  grind

theorem singleLevel (k d : Nat) : ∃ C : Nat, ∀ F : Frame k d, RealPlans F C := by
  obtain ⟨C,_,_,u⟩ := EH25.Opt.Log.huge (Param.density d) (6*(loglog d:Rat)^3)
    (Param.density_pos d) 0
  refine ⟨C,?_⟩
  intro F Q i hi _ r _
  let t := Param.mesh (cap k) d 0
  have pt : 0 < t := Nat.pow_pos (by decide)
  have e : 0 < Param.steps d := Nat.pow_pos (by unfold loglog; omega)
  obtain ⟨A⟩ := layout Q pt hi
  obtain ⟨B⟩ := labels Q pt i
  obtain ⟨j,m⟩ := hasLine A
  refine ⟨t,List.mem_map.mpr ⟨0,List.mem_range.mpr e,rfl⟩,A,B.W,j,?_⟩
  have z := lowerRate A (Slack.fine _ _ _) r
  have w := (R.lt_rat ..).mpr u
  rw [← R.mul_rat,← R.mul_rat] at w
  change 6*factor d < R.rat (C:Rat)*R.rat (Param.density d) at w
  have := mul_le_mul_of_nonneg_left (show R.rat (Param.density d) ≤ 6*A.infoR j by grind)
    (castNN (a:=C))
  have := mul_le_mul_of_nonneg_right (flagBounds A B.W).2
    (show 0 ≤ factor d by have := factorLarge d; grind)
  change A.flagR B.W * factor d < _
  grind

theorem uniform (k : Nat) : ∃ C : Nat, ∀ d, ∀ F : Frame k d, RealPlans F C := by
  obtain ⟨D,h⟩ := eventualPlans k
  suffices ∀ n M : Nat, (∀ d ≥ n, ∀ F : Frame k d, RealPlans F M) →
      ∃ C : Nat, ∀ d, ∀ F : Frame k d, RealPlans F C from this D (fee k) h
  intro n
  induction n with
  | zero => exact fun M f => ⟨M,fun d => f d (Nat.zero_le _)⟩
  | succ n ih =>
    intro M f
    obtain ⟨N,g⟩ := singleLevel k n
    apply ih (N+M)
    intro d hd F
    by_cases e : d = n
    · subst d; exact raisePlans (g F) (Nat.le_add_right ..)
    exact raisePlans (f d (by omega) F) (Nat.le_add_left ..)

end EH26.Analytic
