module
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public section
noncomputable section
namespace DiskSelection
open MeasureTheory Metric

@[expose] def disks {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) (s : Finset ι) : Set ℂ :=
  ⋃ i ∈ s, closedBall (c i) (r i)

@[expose] def NormalStep : Prop :=
  ∀ {ι : Type} (c : ι → ℂ) (r : ι → ℝ) (s : Finset ι) (a : ι),
  a ∈ s → c a = 0 → r a = 1 → (∀ i ∈ s, 0 < r i) → (∀ i ∈ s, r i ≤ 1) →
  ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ u.card < s.card ∧
    (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
    (∀ i ∈ t, ∀ j ∈ u, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
    volume.real (disks c r s) ≤ 39/5 * volume.real (disks c r t) + volume.real (disks c r u)

theorem compact_disks {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) (s : Finset ι) :
    IsCompact (disks c r s) :=
  s.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)
end DiskSelection
