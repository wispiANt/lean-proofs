module

public import EH26.AnalyticSelect
public import EH26.LayoutReal

/-! Displacement at adjacent meshes implies strict real budgets,
and hence gives the paired rational provider. -/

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

open Param (steps)
open Slack.Construction (Assignment layout labels)

def C0 (k : Nat) := (cap k+1)^2*11+1

def Displacements (F : Frame k d) (C : Nat) :=
  ∀ {P : Posterior F} {t i T : Nat} (B : Assignment P (P.Separated t i)),
    (∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1) → 0 < t →
    T = t * Param.ratio d ^ (cap k+1) → i < F.q →
      Nonempty (Transport B T (error C d))

theorem good {C : Nat} (displace : Displacements F C)
    (sel : Selection (cap k) (constant k C) d) : GoodGrid F := by
  intro Q i hi light rich _
  let m := Param.mesh (cap k) d
  have p (j) : 0 < m j := Nat.pow_pos (by decide)
  let A : ∀ j, Layout Q (m j) i := fun j => Classical.choice (layout Q (p j) hi)
  let B : ∀ j, Assignment Q (Q.Separated (m j) i) :=
    fun j => Classical.choice (labels Q (p j) i)
  have step (j) (hj : j < steps d) :
      labelRate (B j).W + 2*error 1 d ≤ cellRate (A (j+1)) +
        R.rat (Param.mismatch (constant k C) d) := by
    obtain ⟨D⟩ := displace (B j) (lightMesh (Nat.succ_le_of_lt hj) light)
      (p j) (Param.nested _ _ j) hi
    exact adjacent D (A (j+1))
  obtain ⟨j,hj,h⟩ := sel (fun j => cellRate (A j)) (fun j => labelRate (B j).W)
    (fun j _ => ⟨lowerRate (A j) (Slack.fine _ _ _) rich,upperRate (A j)⟩) step
  exact ⟨m j,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,A j,(B j).W,h⟩

theorem plans (k C : Nat) : Param.Eventually fun d =>
    ∀ F : Frame k d, Displacements F C → RealPlans F (fee k) := by
  apply (selection (cap k) (constant k C)).map
  intro d h F b
  exact realPlans (good b h)

end EH26.Analytic
