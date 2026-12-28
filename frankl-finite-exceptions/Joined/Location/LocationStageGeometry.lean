module

public import Joined.Location.LocationEndChoice
public import Joined.Location.MeshRegressionLimit

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

/-- Every intermediate width between n-t and rd has relative distance
at most theta from the homogeneous mesh. -/
theorem location_stage_width_bound {s : Sequence} (hs : s.Base) (i : ℕ) (m : ℕ)
    (hm : (s.params i).N₀ ≤ m) (hL : m ≤ (s.params i).r*(s.params i).d) :
    let a := s.params i; let L := a.r*a.d
    ((L-m:ℕ):ℝ)/m ≤ a.θ ∧ a.d+2 ≤ m := by
  intro a L
  have hd : 0 < a.d := by
    have h := (hs.1 i).2.2.1
    have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp h
    have ht : 0 < a.t := (hs.1 i).1.2.1
    have htd : a.t+a.d ≤ a.n := (hs.1 i).1.2.2
    by_contra! hd
    have he : L = 0 := by unfold L; rw [show a.d = 0 by omega,Nat.mul_zero]
    omega
  have hr : 3 ≤ a.r := (hs.1 i).1.1
  have hN : 2*a.d+a.r-3 < a.N₀ := (hs.1 i).2.2.2.1
  have hD : a.d+2 ≤ a.N₀ := by omega
  refine ⟨?_,hD.trans hm⟩
  have hn : a.t ≤ a.n := (Nat.le_add_right a.t a.d).trans (hs.1 i).1.2.2
  have hN₀ : (0:ℝ) < a.N₀ := by exact_mod_cast (show 0 < a.N₀ by omega)
  have he : ((L-a.N₀:ℕ):ℝ) = (a.t:ℝ)+(a.u:ℝ) := by
    rw [Nat.cast_sub (hm.trans hL)]
    unfold Parameters.N₀ Parameters.u
    rw [Nat.cast_sub hn]
    change (L:ℝ)-((a.n:ℝ)-a.t) = (a.t:ℝ)+(((a.r:ℤ)*a.d-a.n:ℤ):ℝ)
    push_cast
    unfold L
    push_cast
    ring
  have hNum : ((L-m:ℕ):ℝ) ≤ ((L-a.N₀:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hm L
  have hM : (a.N₀:ℝ) ≤ m := by exact_mod_cast hm
  exact (div_le_div_of_nonneg_right hNum (Nat.cast_nonneg _)).trans
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN₀ hM).trans_eq (by unfold Parameters.θ; rw [he]))

/-- Both the relative mesh error and the sampling fraction vanish
uniformly over arbitrary sequences of widths in the path range. -/
theorem location_stage_width_limits {s : Sequence} (hs : s.Base) {m : ℕ → ℕ}
    (hm : ∀ᶠ i in atTop, (s.params i).N₀ ≤ m i ∧ m i ≤ (s.params i).r*(s.params i).d) :
    let L i := (s.params i).r*(s.params i).d
    Tendsto (fun i => ((L i-m i:ℕ):ℝ)/m i) atTop (𝓝 0) ∧
      Tendsto (fun i => ((s.params i).d:ℝ)/m i) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, 2 ≤ (s.params i).d ∧ (s.params i).d+2 ≤ m i ∧ m i ≤ L i) := by
  intro L
  have hWidth : Tendsto (fun i => ((L i-m i:ℕ):ℝ)/m i) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hs.2.2
    filter_upwards [hm] with i hi
    exact (location_stage_width_bound hs i (m i) hi.1 hi.2).1
  have hSize : ∀ᶠ i in atTop, 2 ≤ (s.params i).d ∧ (s.params i).d+2 ≤ m i ∧ m i ≤ L i := by
    filter_upwards [hm,(parameter_growth hs).2.eventually_ge_atTop 2] with i hi hd
    exact ⟨hd,(location_stage_width_bound hs i (m i) hi.1 hi.2).2,hi.2⟩
  have hRate : Tendsto (fun i => ((s.params i).d:ℝ)/L i) atTop (𝓝 0) := by
    have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hs.2.1
    refine (tendsto_inv_atTop_zero.comp hR).congr' ?_
    filter_upwards [hs.2.1.eventually_gt_atTop 0,(parameter_growth hs).2.eventually_gt_atTop 0] with i hr hd
    have hr₀ : ((s.params i).r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hd₀ : ((s.params i).d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    change ((s.params i).r:ℝ)⁻¹ = ((s.params i).d:ℝ)/(L i:ℝ)
    unfold L
    push_cast
    field_simp
  exact ⟨hWidth,nearby_mesh_rate_limit hRate hWidth (hSize.mono fun _ hi => ⟨by omega,hi.2.2⟩),hSize⟩

end Window.Location
