module

public import Joined.Location.DeletionDiffuse
public import Joined.Location.DiffuseSmallBall
public import Joined.Location.LocationGeometry

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- The upward transfer of §19.6(b) on the actual homogeneous mesh.
The score stays diffuse, centered and nondecreasing and its normalized
second moment tends to one. -/
theorem location_diffuse_deletion {s : Sequence} (hs : s.Base)
    {f : (i : ℕ) → Test (s.params i).n} (hf : DiffuseClose s f) :
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ,
      (∀ᶠ i in atTop, Monotone (v i) ∧ ∑ j, v i j = 0) ∧
      Tendsto (fun i => (∑ j, (v i j)^2)/(s.params i).r) atTop (𝓝 1) ∧
      Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) ∧
      Tendsto (fun i => expectation (slice ((s.params i).r*(s.params i).d) (s.params i).d)
        (fun X => |deletionTest (s.params i).d (f i) X-halfspaceScore (v i) X|)) atTop (𝓝 0) := by
  obtain ⟨_,u,hu,huMax,hFit⟩ := hf
  let l i := (s.params i).n
  let L i := (s.params i).r*(s.params i).d
  let k i := (s.params i).d
  have hFacts (i : ℕ) : 0 < k i ∧ k i < l i ∧ l i ≤ L i ∧ 2*k i ≤ l i := by
    obtain ⟨hv,_,hui,hSize,_⟩ := hs.1 i
    change 0 ≤ (L i:ℤ)-(l i:ℤ) at hui
    have ht := hv.2.1
    have hnl := hv.2.2
    have hr := hv.1
    unfold Parameters.N₀ at hSize
    change 2*k i + (s.params i).r-3 < l i-(s.params i).t at hSize
    change (s.params i).t+k i ≤ l i at hnl
    have hℓ : l i ≤ L i := by exact_mod_cast sub_nonneg.mp hui
    have hkp : 0 < k i := by
      by_contra! h
      have hk₀ : k i = 0 := by omega
      have hL₀ : L i = 0 := by change (s.params i).r*k i = 0; simp [hk₀]
      omega
    exact ⟨hkp,by omega,hℓ,by omega⟩
  have hl (i : ℕ) : 0 < l i := (hFacts i).1.trans (hFacts i).2.1
  have hL (i : ℕ) : 0 < L i := (hl i).trans_le (hFacts i).2.2.1
  let η i := ((L i-l i:ℕ):ℝ)/l i
  have hη : Tendsto η atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hs.2.2 (fun i => by unfold η; positivity) ?_
    intro i
    have h := (rate_bound (hs.1 i).1 (hs.1 i).2.2.1).2.1
    have he : ((L i-l i:ℕ):ℝ) = ((s.params i).u:ℝ) := by
      rw [Nat.cast_sub (hFacts i).2.2.1]
      simp [Parameters.u,L,l]
    dsimp [η]
    rw [he]
    exact h
  let v i := upwardMeshScore (L := L i) (hl i) (u i)
  have hU : ∀ᶠ i in atTop, (k i:ℝ)/l i*(∑ j, (u i j)^2) = 1 := hu.mono fun _ hi => hi.2.2
  have hBall := diffuse_small_ball u
    (hu.mono fun i hi => ⟨(hFacts i).2.2.2,hi.2.1⟩) (tendsto_const_nhds.congr' (hU.mono fun _ hi => hi.symm)) huMax
  refine ⟨v,?_,?_,?_,?_⟩
  · filter_upwards [hu] with i hi
    exact ⟨upward_mesh_score_mono (hl i) (u i) hi.1,
      upward_mesh_score_centered (hl i) (hL i) (u i) hi.2.1⟩
  · let E i := (∑ j, (v i j)^2)/(s.params i).r
    have hE₀ (i : ℕ) : 0 ≤ E i := by unfold E; positivity
    have hEq (i : ℕ) : (k i:ℝ)/L i*(∑ j, (v i j)^2) = E i := by
      have hk : (0:ℝ) < k i := by exact_mod_cast (hFacts i).1
      have hr : (0:ℝ) < (s.params i).r := by exact_mod_cast (show 0 < (s.params i).r by have := (hs.1 i).1.1; omega)
      change (k i:ℝ)/(((s.params i).r*k i:ℕ):ℝ)*(∑ j, (v i j)^2) = _
      push_cast
      unfold E
      field_simp
    have hRoot : Tendsto (fun i => √(E i)) atTop (𝓝 1) := by
      apply Metric.tendsto_nhds.2
      intro δ hδ
      have hSmall := hη.eventually (gt_mem_nhds (show 0 < δ^2/12 by positivity))
      filter_upwards [hu,hSmall] with i hi hz
      have h := upward_mesh_score_norm_gap (hl i) (hFacts i).2.2.1 (hFacts i).1 (u i) hi.1 hi.2.2
      change (1-√((k i:ℝ)/L i*(∑ j, (v i j)^2)))^2 ≤ 12*((L i-l i:ℕ):ℝ)/l i at h
      rw [hEq] at h
      rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hδ.le, sq_abs]
      have hz' : η i < δ^2/12 := hz
      rw [mul_div_assoc] at h
      have hZ := (lt_div_iff₀ (by norm_num : (0:ℝ)<12)).1 hz'
      nlinarith only [h,hZ]
    have h := hRoot.pow 2
    simp_rw [Real.sq_sqrt (hE₀ _),one_pow] at h
    exact h
  · refine tendsto_const_nhds.squeeze huMax (fun i => by unfold maxAbs; positivity) ?_
    intro i
    have h₀ : 0 ≤ maxAbs (u i) := by unfold maxAbs; positivity
    have hU' (j : Fin (l i)) : |u i j| ≤ maxAbs (u i) := by
      have hj : (|u i j|).toNNReal ≤ univ.sup (fun x => (|u i x|).toNNReal) :=
        le_sup (f := fun x => (|u i x|).toNNReal) (mem_univ j)
      have hh := NNReal.coe_le_coe.mpr hj
      simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using hh
    have hx := upward_mesh_score_bound (L := L i) (hl i) (u i) (maxAbs (u i)) h₀ hU'
    have hSup : (univ.sup (fun x => Real.toNNReal |v i x|)) ≤
        (univ.sup (fun x => Real.toNNReal |u i x|)) := by
      apply Finset.sup_le
      intro j _
      have hh := Real.toNNReal_mono (hx j)
      simpa only [maxAbs,Real.toNNReal_coe] using hh
    exact NNReal.coe_le_coe.mpr hSup
  · exact diffuse_deletion_limit hl (.of_forall fun i =>
      ⟨(hFacts i).1,(hFacts i).2.1,(hFacts i).2.2.1⟩) f u hu hFit
      ⟨8, by norm_num, hBall⟩ hη

end Window.Location
