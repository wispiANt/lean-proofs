module

public import Joined.Location.MeshRegressionLimit
public import Joined.Location.UniformPathFit

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- The projected halfspace on a nearby shorter mesh approximates the
uniform pullback of the long-mesh halfspace. -/
theorem nearby_halfspace_pullback_limit {m L d : ℕ → ℕ} (hL : ∀ i, 0 < L i)
    (hDims : ∀ᶠ i in atTop, 0 < d i ∧ d i < m i ∧ m i ≤ L i)
    (hDense : ∀ᶠ i in atTop, 2*d i ≤ L i)
    (v : (i : ℕ) → Fin (L i) → ℝ)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0)
    (hE : Tendsto (fun i => (d i:ℝ)/L i*(∑ x,(v i x)^2)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hWidth : Tendsto (fun i => ((L i-m i:ℕ):ℝ)/m i) atTop (𝓝 0)) :
    Tendsto (fun i => testDistance (d i) (insertionTest (halfspaceScore (v i)))
      (halfspaceScore (downwardMeshScore (l := m i) (hL i) (v i)))) atTop (𝓝 0) := by
  have hData : ∀ᶠ i in atTop, 2*d i ≤ L i ∧ Centered (v i) := by
    filter_upwards [hDense,hV] with i hd hv
    exact ⟨hd,hv.2⟩
  have hBall := diffuse_small_ball v hData hE hMax
  have hId : Tendsto (fun i => expectation (slice (L i) (d i))
      (fun X => |halfspaceScore (v i) X-halfspaceScore (v i) X|)) atTop (𝓝 0) := by
    simp only [sub_self,abs_zero,expectation,sum_const_zero,zero_div]
    exact tendsto_const_nhds
  exact diffuse_insertion_limit hL hDims (fun i => halfspaceScore (v i)) v hV hE hId
    ⟨8,by norm_num,hBall⟩ hWidth

/-- At any contraction stage, approximation to the corresponding
uniform contraction path gives the correct projected halfspace fit. -/
theorem contraction_stage_fit_limit {m n L d : ℕ → ℕ}
    (hDims : ∀ᶠ i in atTop, d i ≤ m i ∧ m i ≤ n i ∧ n i ≤ L i)
    (f : (i : ℕ) → Test (n i)) (g : (i : ℕ) → Test (m i)) (H : (i : ℕ) → Test (L i))
    (hOrig : Tendsto (fun i => testDistance (d i) (f i) (insertionTest (H i))) atTop (𝓝 0))
    (hPath : Tendsto (fun i => testDistance (d i) (g i) (insertionTest (f i))) atTop (𝓝 0)) :
    Tendsto (fun i => testDistance (d i) (g i) (insertionTest (H i))) atTop (𝓝 0) := by
  have h := hPath.add hOrig
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by
    unfold testDistance expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ h
  filter_upwards [hDims] with i hi
  have h' := insertion_test_distance_le hi.1 hi.2.1 (f i) (insertionTest (H i))
  rw [insertion_test_composition hi.2.1 hi.2.2] at h'
  exact (test_distance_triangle (g i) (insertionTest (f i)) (insertionTest (H i))).trans
    (add_le_add (le_refl _) h')

/-- At any expansion stage, the uniform contraction and deletion
comparisons, together with the projected halfspaces at the core and
the current width, determine the diffuse approximation. -/
theorem expansion_stage_fit_limit {k n m L d : ℕ → ℕ}
    (hDims : ∀ᶠ i in atTop, d i ≤ k i ∧ k i ≤ n i ∧ k i ≤ m i ∧ n i ≤ L i ∧ m i ≤ L i)
    (f : (i : ℕ) → Test (n i)) (g : (i : ℕ) → Test (k i)) (F : (i : ℕ) → Test (m i))
    (H : (i : ℕ) → Test (L i)) (Hₖ : (i : ℕ) → Test (k i)) (Hₘ : (i : ℕ) → Test (m i))
    (hBinₖ : ∀ᶠ i in atTop, ∀ X ∈ slice (k i) (d i), Hₖ i X = 0 ∨ Hₖ i X = 1)
    (hBinₘ : ∀ᶠ i in atTop, ∀ X ∈ slice (m i) (d i), Hₘ i X = 0 ∨ Hₘ i X = 1)
    (hOrig : Tendsto (fun i => testDistance (d i) (f i) (insertionTest (H i))) atTop (𝓝 0))
    (hCore : Tendsto (fun i => testDistance (d i) (g i) (insertionTest (f i))) atTop (𝓝 0))
    (hPath : Tendsto (fun i => testDistance (d i) (F i) (deletionTest (d i) (g i))) atTop (𝓝 0))
    (hFitₘ : Tendsto (fun i => testDistance (d i) (insertionTest (H i)) (Hₘ i)) atTop (𝓝 0))
    (hFitₖ : Tendsto (fun i => testDistance (d i) (insertionTest (H i)) (Hₖ i)) atTop (𝓝 0)) :
    Tendsto (fun i => testDistance (d i) (F i) (Hₘ i)) atTop (𝓝 0) := by
  have h := ((((hPath.add hCore).add hOrig).add (hFitₘ.const_mul 3)).add (hFitₖ.const_mul 2))
  simp only [add_zero,mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by
    unfold testDistance expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ h
  filter_upwards [hDims,hBinₖ,hBinₘ] with i hi hk hm
  exact two_leg_fit_of_uniform hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
    (f i) (g i) (F i) (Hₘ i) (Hₖ i) (H i) hm hk

end Window.Location
