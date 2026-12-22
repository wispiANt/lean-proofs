module

public import EH26.AnalyticRates

/-! Strict supplement budget from a relative log-cost comparison.
The choice of the constant is independent of the dyadic level. -/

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

variable (A : Layout P t i) (B : Windows P.xs (P.Separated t i))

theorem averageBound {a : R} (ha : 1 ≤ a) :
    A.flagR B * a ≤ R.rat (cap k:Rat) *
      (2*cellRate A + 8*(a*a)*(labelRate B - cellRate A)) := by
  have eq : A.flagR B = sumR A.ids (fun j => wt A j * sumR (A.path j) (A.missedR B)) :=
    contrib A (A.missedR B)
  rw [eq,cellRate,labelRate,averageRate A,averageRate A,← sright,← subSum,← smul,← smul,
    ← sadd,← smul]
  apply leSum
  intro j hj
  have := mul_le_mul_of_nonneg_left (pathBound A B hj ha) (wtNN A hj)
  grind

def factor (d : Nat) := R.rat ((loglog d:Rat)^3)
def scale (d : Nat) := (loglog d)^6
def fee (k : Nat) := 36*cap k + 1

theorem factorLarge (d : Nat) : 1 ≤ factor d := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ (loglog d)^3 from
    Nat.pow_pos (by unfold loglog; omega))
  rw [Rat.natCast_ofNat,Rat.natCast_pow] at h
  exact castLe h

theorem square (d : Nat) : factor d * factor d = R.rat (scale d:Rat) := by
  rw [factor,R.mul_rat,scale,Rat.natCast_pow]
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_assoc]

def Close := R.rat (scale d:Rat) * (labelRate B - cellRate A) ≤ 2*cellRate A

theorem strictBudget (h : Close A B) (positive : 0 < cellRate A) : A.StrictBudget B (fee k) := by
  obtain ⟨j,w⟩ := hasLine A
  refine ⟨j,?_⟩
  have t := averageBound A B (factorLarge d)
  rw [square] at t
  unfold Close at h
  have r := mul_le_mul_of_nonneg_left h (castNN (a:=cap k))
  have u := mul_le_mul_of_nonneg_left w (castNN (a:=cap k))
  rw [fee,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat,
    ← R.add_rat,← R.mul_rat]
  change A.flagR B * factor d < (36*R.rat (cap k:Rat)+1)*A.infoR j
  grind

def GoodGrid (F : Frame k d) :=
  ∀ P : Posterior F, ∀ i < F.q, (∀ x ∈ P.xs, 3*P.μ x ≤ 4*limit k d) →
    7*Param.density d ≤ 8*P.density i → (∀ t ∈ meshes k d, Interior P t i) →
      ∃ t ∈ meshes k d, ∃ A : Layout P t i, ∃ B : Windows P.xs (P.Separated t i),
        Close A B

theorem realPlans (h : GoodGrid F) : RealPlans F (fee k) := by
  intro Q i hi e f z
  obtain ⟨t,ht,A,B,c⟩ := h Q i hi e f z
  refine ⟨t,ht,A,B,strictBudget A B c ?_⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  have := lowerRate A (Slack.fine _ _ _) f
  have p : (0:R) < R.rat (Param.density d) := (R.lt_rat ..).mpr (Param.density_pos d)
  grind

end EH26.Analytic
