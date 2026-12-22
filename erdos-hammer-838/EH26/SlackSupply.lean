module

public import EH26.SlackDebit

/-! Reduction of the dense observation problem to real interval
plans with a strict local estimate at one mesh. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Cells.Grid (loglog largest)
open EH25.Opt (cap)

def meshes (k d : Nat) := (List.range (Param.steps d)).map (Param.mesh (cap k) d)

/-- The real input is needed only away from grid boundaries. -/
def RealPlans (F : Frame k d) (C : Nat) :=
  ∀ Q : Posterior F, ∀ i < F.q, (∀ x ∈ Q.xs, 3*Q.μ x ≤ 4*limit k d) →
    7*Param.density d ≤ 8*Q.density i → (∀ t ∈ meshes k d, Interior Q t i) →
      ∃ t ∈ meshes k d, ∃ A : Layout Q t i, ∃ B : Windows Q.xs (Q.Separated t i),
        A.StrictBudget B C

structure Pair (P : Posterior F) (i C : Nat) where
  Q : Posterior F
  z : Point
  a : Rat
  b : Rat
  prep : Prep P Q z a b
  large : 3 ≤ 4*a
  t : Nat
  size : t ≤ largest (cap k) d
  D : Dense Q t i
  rare : D.Rare C
  debit : Param.density d ≤ 3*spendAt D
  toll : prep.stage.law.mean
      (fun j => (prep.stage.after j).avg (fun x => Potential.value (prep.toll j x))) ≤
      Param.density d/(loglog d:Rat)^2

def Provider (F : Frame k d) (C : Nat) :=
  ∀ P : Posterior F, Light P → ∀ i, Rich P i → Pair P i C

theorem supply {C : Nat} (real : RealPlans F C) :
    Nonempty (Provider F (Param.flagBudget k C)) := by
  have ex (P : Posterior F) (l : Light P) (i : Nat) (h : Rich P i) :
      Nonempty (Pair P i (Param.flagBudget k C)) := by
    have small : ∀ x ∈ P.xs, 8*P.μ x ≤ 1 := by
      intro x hx
      have := l x hx; have := (small_limit k d).2; grind
    have pos : ∀ t ∈ meshes k d, 0 < t := by
      intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact Nat.pow_pos (by decide)
    obtain ⟨Q,z,a,b,H,g⟩ := generic P i small (meshes k d) pos
    obtain ⟨t,ht,A,B,r⟩ := real Q i h.1 (H.lift.light l) (H.lift.rich l h) g
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    obtain ⟨S,p,D,e,w⟩ := rounded H l h (g _ ht) (fine _ _ _) r
    have v := (Param.mesh_bounds (cap k) d (Nat.le_of_lt (List.mem_range.mp hj))).2
    exact ⟨⟨S,z,a,b,p,H.large,_,v,D,e,w,prep_bound p H.large H.loss H.gap l⟩⟩
  exact ⟨fun P l i h => Classical.choice (ex P l i h)⟩

end EH26.Slack
