module

public import Joined.FirstStopFieldBound
public import Joined.FrozenTrialDiscrepancy
public import Joined.PairFieldCoupling
public import Joined.PrivateFirstStopMass

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The containing probability field in the pair projection. -/
noncomputable def pairContainingField {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) : HiddenField a where
  mode := .contains
  insideSize := (2*(b.K : ℤ)+z).toNat
  outsideSize := (2*(b.g : ℤ)-z).toNat
  test := aggregateTrialPass f z
  center := if z ≤ 0 then 1 else 0

/-- The single-row avoiding probability field in the pair projection. -/
noncomputable def pairAvoidingField {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) : HiddenField a where
  mode := .avoids
  insideSize := ((b.K : ℤ)+z).toNat
  outsideSize := ((b.g : ℤ)-z).toNat
  test := private_rank_mean f z
  center := if z ≤ 0 then 1 else 0

/-- Outside the rank clip, continuation of an avoiding probability is
deterministic, including when the hidden slice is empty there. -/
noncomputable def pairAvoidingExtended {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (X : Row a.n) : ℝ :=
  if z ≤ -(M : ℤ) then 1 else if (M : ℤ) < z then 0 else (pairAvoidingField f z).value b X

/-- The actual field of Section 24.3, evaluated on the observed row.
The rank clips only collect summands whose centered tests can vary. -/
noncomputable def pairProjectionFieldValue {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (X : Row a.n) : ℝ :=
  (∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)),
      ((pairContainingField f z).value b X-(pairContainingField f z).center)) -
  ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
      ((pairAvoidingField f j).value b X-(pairAvoidingField f j).center)

private theorem pairing_shifted_avoiding_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) (M : ℤ)) (X : Row a.n) :
    (∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)),
      (pairAvoidingExtended f (z-i) X-(if z-i ≤ 0 then 1 else 0))) =
    ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
      ((pairAvoidingField f j).value b X-(pairAvoidingField f j).center) := by
  classical
  let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  let Y := Z.filter (fun z => z-i ∈ J)
  let d (z : ℤ) := pairAvoidingExtended f (z-i) X-(if z-i ≤ 0 then 1 else 0)
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hz (z : ℤ) (_ : z ∈ Z) (hz : z ∉ Y) : d z = 0 := by
    by_cases hc : z-i ≤ -(M : ℤ)
    · simp only [d,pairAvoidingExtended,if_pos hc,if_pos (show z-i ≤ 0 by omega),sub_self]
    · have hZ : z ∈ Z := ‹z ∈ Z›
      have hAbove : (M : ℤ) < z-i := by
        by_contra! hh
        exact hz (mem_filter.mpr ⟨hZ,mem_Ioc.mpr ⟨by omega,hh⟩⟩)
      simp only [d,pairAvoidingExtended,if_neg hc,if_pos hAbove,if_neg (show ¬ z-i ≤ 0 by omega),sub_self]
  change (∑ z ∈ Z, d z) = _
  rw [← sum_subset (filter_subset _ _) hz]
  refine sum_nbij' (fun z => z-i) (fun j => j+i) ?_ ?_ ?_ ?_ ?_
  · exact fun z hz => (mem_filter.mp hz).2
  · intro j hj
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa only [Int.add_sub_cancel] using (mem_Ioc.mpr ⟨hL,hU⟩ : j ∈ J)⟩
  · intro z _
    omega
  · intro j _
    omega
  · intro z hz
    have ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hz).2
    simp only [d,pairAvoidingExtended,not_le.mpr hl,not_lt.mpr hu,if_false,pairAvoidingField]

/-- A fixed stopped row has the exact first-stop discrepancy sum using
the actual pair projection field and the extended avoiding tests. -/
theorem pair_projection_first_stop_discrepancy {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) (M : ℤ)) (X : Row a.n) :
    |(i : ℝ)-pairProjectionFieldValue f X| ≤
    ∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)),
      |(pairContainingField f z).value b X-pairAvoidingExtended f (z-i) X| := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have H := first_stop_field_discrepancy (-2*(M : ℤ)) (2*(M : ℤ)) i
    (by omega) (by omega) (fun z => (pairContainingField f z).value b X)
    (fun j => pairAvoidingExtended f j X)
  rw [sum_sub_distrib,pairing_shifted_avoiding_sum f i hi X] at H
  exact H

end WindowRanks
