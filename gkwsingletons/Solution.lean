module

public import Normalized

@[expose] public section
open Filter Topology
open scoped Classical

/-- Fibres of restriction off the first coordinate form a parallel edge tiling. -/
theorem gkwR_pos (d : ℕ) (hd : 1 ≤ d) : 0 < gkwF 2 d {1,2} := by
  let k : Fin d := ⟨0, hd⟩
  let E (a : GKWPoint 2 d) := {x : GKWPoint 2 d | ∀ i, i ∉ ({k} : Finset (Fin d)) → x i = a i}
  unfold gkwF
  apply Nat.cast_pos.mpr
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  refine ⟨Set.range E, ?_, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨1, by simp, {k}, a, by simp, rfl⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    apply Set.disjoint_left.mpr
    intro x ha hb
    apply h
    ext y
    have e : ∀ i, i ∉ ({k} : Finset (Fin d)) → a i = b i :=
      fun i hi => (ha i hi).symm.trans (hb i hi)
    exact ⟨fun h i hi => (h i hi).trans (e i hi),
      fun h i hi => (h i hi).trans (e i hi).symm⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨E x, ⟨x,rfl⟩, fun _ _ => rfl⟩

namespace Singleton

def Sharp : Prop := Tendsto (fun d : ℕ =>
    Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2}) / (gkwN d / Real.sqrt d))
    atTop (𝓝 (2 * Real.sqrt (Real.sqrt 3 - 1)))

theorem bounds_of_sharp (h : Sharp) : ∀ᶠ d : ℕ in atTop,
    let a := Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2})
    1 * (gkwN d / Real.sqrt d) ≤ a ∧ a ≤ 2 * (gkwN d / Real.sqrt d) := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h1 : 5/4 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h2 : Real.sqrt 3 < 2 := by nlinarith
  have hs := Real.sq_sqrt (show 0 ≤ Real.sqrt 3 - 1 by linarith)
  have l : 1 < 2 * Real.sqrt (Real.sqrt 3 - 1) := by
    nlinarith [Real.sqrt_nonneg (Real.sqrt 3 - 1)]
  have u : 2 * Real.sqrt (Real.sqrt 3 - 1) < 2 := by nlinarith
  unfold Sharp at h
  filter_upwards [h.eventually (Ioo_mem_nhds l u), eventually_gt_atTop 0] with d hd hd0
  have hp : 0 < gkwN d / Real.sqrt d := by unfold gkwN; positivity
  exact ⟨((lt_div_iff₀ hp).mp hd.1).le, ((div_lt_iff₀ hp).mp hd.2).le⟩

theorem target_of_sharp (h : Sharp) : wishpool_target_prop :=
  ⟨1, 2, by norm_num, by norm_num, bounds_of_sharp h⟩

end Singleton

theorem singleton_log_limit :
    Tendsto (fun d : ℕ =>
      Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2}) / (gkwN d / Real.sqrt d))
      atTop (𝓝 (2 * Real.sqrt (Real.sqrt 3 - 1))) := by
  have pos : ∀ᶠ d : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < CubeWeighted.Z d t := by
    filter_upwards [eventually_ge_atTop 1] with d hd t ht
    exact (gkwR_pos d hd).trans_le (CubeWeighted.weight_lower d t ht.1)
  refine Singleton.bridge pos ?_ (Singleton.uniform pos)
  filter_upwards [eventually_ge_atTop 1,pos] with d hd hp t ht
  exact (Singleton.basic hd ht.1 (hp t ht)).1

theorem singleton_bounds : ∀ᶠ d : ℕ in atTop,
    let a := Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2})
    1 * (gkwN d / Real.sqrt d) ≤ a ∧ a ≤ 2 * (gkwN d / Real.sqrt d) :=
  Singleton.bounds_of_sharp singleton_log_limit

theorem wishpool_solution : wishpool_target_prop :=
  Singleton.target_of_sharp singleton_log_limit
