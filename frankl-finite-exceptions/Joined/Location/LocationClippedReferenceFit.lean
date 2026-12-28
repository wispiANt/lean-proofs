module

public import Joined.Location.InsertionApproximation
public import Joined.Location.LocationClippedValid

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The first or second clipping fit against the capped test also
fits the lower cell-averaged test, since their mean difference vanishes. -/
theorem location_clipped_reference_fit {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hS : (locationClipped hs ε v).Valid ε) (hY : Tendsto (locationGain hs ε) atTop (𝓝 0)) :
    Tendsto (fun i => expectation (slice ((s.params i).r*(s.params i).d) (s.params i).d)
      (fun X => |locationF0 s ε i X-halfspaceScore (v i) X|)) atTop (𝓝 0) := by
  let S := locationClipped hs ε v
  let A := locationHomogeneous s ε
  have hFit := hS.2.2.2.2
  have hTop := hY.add hFit
  rw [add_zero] at hTop
  refine squeeze_zero' (Eventually.of_forall fun _ => by
    unfold expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ hTop
  filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁,
    hs.2.1.eventually_ge_atTop 2,(parameter_growth hs).2.eventually_gt_atTop 0] with i hi hr hd
  let L := S.N i
  let t := √(((L-1:ℕ):ℝ)/(L:ℝ))
  let d := S.d i
  let G := locationG0 s hs ε i
  let F := locationF0 s ε i
  let H := halfspaceScore (v i)
  have hL : 1 < L := lt_of_lt_of_le (show 1 < (s.params i).r from hr) (Nat.le_mul_of_pos_right _ hd)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < L-1 by omega))
    (by exact_mod_cast (show 0 < L by omega)))
  have hH : S.threshold i = H := halfspace_score_pos_scale (v i) ht
  have hDistance : testDistance d F G = locationGain hs ε i := by
    unfold testDistance locationGain HomogeneousSequence.average expectation
    change (∑ X ∈ slice L d,|F X-G X|)/((slice L d).card:ℝ) =
      (∑ X ∈ slice L d,G X)/((slice L d).card:ℝ)-(∑ X ∈ slice L d,F X)/((slice L d).card:ℝ)
    rw [← sub_div]
    congr 1
    calc
      _ = (∑ X ∈ slice L d,(G X-F X)) := sum_congr rfl fun X hX =>
        (abs_of_nonpos (sub_nonpos.mpr (hi.2.2.1 X hX))).trans (neg_sub _ _)
      _ = _ := sum_sub_distrib G F
  have hh := test_distance_triangle (d := d) F G H
  rw [hDistance] at hh
  change testDistance d F H ≤ locationGain hs ε i+testDistance d G (S.threshold i)
  rw [hH]
  exact hh

end Window.Location
