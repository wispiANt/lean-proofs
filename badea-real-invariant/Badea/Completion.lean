module

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
Adapted from Anthropic's `isp-hilbert-spaces/Minimal/Limit.lean`.
The orthonormal basis extension and the coordinate maps now use real scalars.
We allow repeated dimensions and take the closed union in the ambient sequence
space. No strict increase or lower bound on the dimensions is required.
-/

open Module TopologicalSpace
open scoped InnerProductSpace

noncomputable section
namespace Badea

/-- An orthonormal basis of `E`, pushed through an isometry `V : E → F`, extends to an
orthonormal basis of `F`. -/
private theorem embed_extend {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (V : E →ₗᵢ[ℝ] F) (h : finrank ℝ E ≤ finrank ℝ F)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) :
    ∃ b' : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∀ i, b' (Fin.castLE h i) = V (b i) := by
  classical
  let v : Fin (finrank ℝ F) → F := fun j =>
    if hj : j.val < finrank ℝ E then V (b ⟨j.val, hj⟩) else 0
  let s : Set (Fin (finrank ℝ F)) := {j | j.val < finrank ℝ E}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < finrank ℝ E := hi
    have hj' : j.val < finrank ℝ E := hj
    have h1 : s.domRestrict v ⟨i, hi⟩ = V (b ⟨i.val, hi'⟩) := dite_eq_left hi'
    have h2 : s.domRestrict v ⟨j, hj⟩ = V (b ⟨j.val, hj'⟩) := dite_eq_left hj'
    rw [h1, h2, LinearIsometry.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', fun i => ?_⟩
  have hi : (Fin.castLE h i).val < finrank ℝ E := i.isLt
  rw [hb' _ hi]
  exact dite_eq_left hi

/-- The standard unit vectors of `ℓ²`. -/
private def embed_e (i : ℕ) : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 i (1 : ℝ)

-- Adapted via Minimal/Limit.lean from Mathlib/Analysis/InnerProductSpace/l2Space.lean,
-- HilbertBasis.orthonormal. Copyright (c) 2022 Heather Macbeth. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
private theorem embed_e_orthonormal : Orthonormal ℝ embed_e := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold embed_e
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The isometry sending the `i`-th vector of an orthonormal basis to the `i`-th unit vector. -/
private theorem embed_iso {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ E) :
    ∃ J : E →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2, ∀ i, J (b i) = embed_e i.val := by
  let f : E →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 := b.toBasis.constr ℝ fun i => embed_e i.val
  have hf : ∀ i, f (b.toBasis i) = embed_e i.val := fun i => b.toBasis.constr_basis ℝ _ i
  have h1 : Orthonormal ℝ b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  have h2 : Orthonormal ℝ (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = embed_e ∘ Fin.val := funext hf
    rw [this]
    exact embed_e_orthonormal.comp _ Fin.val_injective
  exact ⟨f.isometryOfOrthonormal h1 h2, fun i => hf i⟩


private theorem compatible_maps (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℝ (K n)] [∀ n, FiniteDimensional ℝ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℝ] K (n + 1)) :
    ∃ J : ∀ n, K n →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2,
      ∀ n v, J (n + 1) (V n v) = J n v := by
  have hV (n : ℕ) : finrank ℝ (K n) ≤ finrank ℝ (K (n+1)) :=
    LinearMap.finrank_le_finrank_of_injective (f := (V n).toLinearMap) (V n).injective
  choose nxt hnxt using fun n => embed_extend (V n) (hV n)
  let b : ∀ n, OrthonormalBasis (Fin (finrank ℝ (K n))) ℝ (K n) := fun n =>
    Nat.rec (motive := fun n => OrthonormalBasis (Fin (finrank ℝ (K n))) ℝ (K n))
      (stdOrthonormalBasis ℝ (K 0)) nxt n
  have hb : ∀ n i, b (n + 1) (Fin.castLE (hV n) i) = V n (b n i) := fun n i =>
    hnxt n (b n) i
  choose J hJ using fun n => embed_iso (b n)
  refine ⟨J, ?_⟩
  · intro n v
    have : (J (n + 1)).toLinearMap ∘ₗ (V n).toLinearMap = (J n).toLinearMap := by
      refine (b n).toBasis.ext fun i => ?_
      change J (n + 1) (V n (b n i)) = J n (b n i)
      rw [← hb, hJ, hJ]
      rfl
    exact LinearMap.congr_fun this v

/-- Compatible images form an increasing sequence of subspaces. -/
theorem monotone_images {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℝ (K n)] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : ∀ n, K n →ₗᵢ[ℝ] K (n+1))
    (J : ∀ n, K n →ₗᵢ[ℝ] H) (hJ : ∀ n x, J (n+1) (V n x) = J n x) :
    Monotone (fun n => Set.range (J n)) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x,rfl⟩
  exact ⟨V n x, hJ n x⟩

/-- A separable real Hilbert completion of the increasing system, with
coordinate maps given by adjoints. -/
theorem exists_completion (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℝ (K n)] [∀ n, FiniteDimensional ℝ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℝ] K (n+1)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧ SeparableSpace H ∧
      ∃ (J : ∀ n, K n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] K n),
        (∀ n x, J (n+1) (V n x) = J n x) ∧ Dense (⋃ n, Set.range (J n)) ∧
        (∀ n, ‖P n‖ ≤ 1) ∧ (∀ n x, P n (J n x) = x) ∧
        (∀ n x y, ⟪x, P n y⟫_ℝ = ⟪J n x, y⟫_ℝ) := by
  obtain ⟨F,hF⟩ := compatible_maps K V
  let R := fun n => LinearMap.range (F n).toLinearMap
  have hmon : Monotone R := fun _ _ h => monotone_images V F hF h
  let A := ⨆ n, R n
  let H := A.topologicalClosure
  let : CompleteSpace H := A.isClosed_topologicalClosure.completeSpace_coe
  have hmem (n : ℕ) (x : K n) : F n x ∈ H :=
    A.le_topologicalClosure (le_iSup R n (show F n x ∈ R n from ⟨x,rfl⟩))
  let J : ∀ n, K n →ₗᵢ[ℝ] H := fun n =>
    { toLinearMap := (F n).toLinearMap.codRestrict H (hmem n)
      norm_map' := fun x => (F n).norm_map x }
  have hd : Dense (⋃ n, Set.range (J n)) := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx : x.val ∈ closure (A : Set (lp (fun _ : ℕ => ℝ) 2)) := x.property
    obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx ε hε
    unfold A at hy
    rw [Submodule.coe_iSup_of_directed R hmon.directed_le] at hy
    obtain ⟨n,z,rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨J n z, Set.mem_iUnion.mpr ⟨n,z,rfl⟩, hyx⟩
  have hsep : SeparableSpace H :=
    hd.isSeparable_iff.mp (IsSeparable.iUnion fun n => isSeparable_range (J n).continuous)
  let P := fun n => ContinuousLinearMap.adjoint (J n).toContinuousLinearMap
  refine ⟨H, inferInstance, inferInstance, inferInstance, hsep, J, P,
    fun n x => Subtype.ext (hF n x), hd, ?_, ?_, ?_⟩
  · intro n
    unfold P
    rw [LinearIsometryEquiv.norm_map]
    exact (J n).norm_toContinuousLinearMap_le
  · intro n x
    apply ext_inner_right ℝ
    intro y
    unfold P
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (J n).inner_map_map x y
  · intro n x y
    unfold P
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl

open Filter Topology

/-- Strong convergence follows from a uniform norm bound and convergence
on a dense set. In the tower the set is the union of the stage images and
the maps can be varying monomials of the limit operator. -/
theorem strong_of_dense {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set H} (hd : Dense S) (U : ℕ → H →L[ℝ] H) (B : H →L[ℝ] H)
    (M : ℝ) (hM : ∀ n, ‖U n‖ ≤ M)
    (hlim : ∀ x ∈ S, Tendsto (fun n => U n x) atTop (𝓝 (B x))) :
    ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (B x)) := by
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm0 := (norm_nonneg _).trans (hM 0)
  have hc : 0 < M + ‖B‖ + 1 := by positivity
  obtain ⟨y,hy,hxy⟩ := hd.exists_dist_lt x (show 0 < ε / 2 / (M + ‖B‖ + 1) by positivity)
  rw [dist_eq_norm, lt_div_iff₀ hc] at hxy
  filter_upwards [Metric.tendsto_nhds.mp (hlim y hy) (ε / 2) (by positivity)] with n hn
  refine (dist_triangle4 _ (U n y) (B y) _).trans_lt ?_
  rw [dist_comm (B y) (B x), dist_eq_norm (U n x), dist_eq_norm (B x),
    ← map_sub, ← map_sub]
  have hu := ((U n).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
  linarith [B.le_opNorm (x-y), norm_nonneg (x-y)]

end Badea
