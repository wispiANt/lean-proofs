module

public import Joined.HiddenLevelDecomposition

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

private noncomputable def sliceLevelProjection (n k i : ℕ) : (Row n → ℝ) →ₗ[ℝ] (Row n → ℝ) :=
  (Last.Lev.ext (univ : Row n) k).comp ((pr (univ : Row n) k i).comp (res (univ : Row n) k))

private theorem slice_projection_level {n k i : ℕ} (g : Row n → ℝ) :
    Last.Level (univ : Row n) k i (sliceLevelProjection n k i g) :=
  mem_level (pr_mem _)

private theorem slice_projection_sum {n k : ℕ} (g : Row n → ℝ)
    (X : Row n) (hX : X ∈ slice n k) :
    (∑ i ∈ range (k+1), sliceLevelProjection n k i g X) = g X := by
  have H := pr_sum (res (univ : Row n) k g)
  apply_fun (Last.Lev.ext (univ : Row n) k) at H
  rw [map_sum] at H
  have h := congrFun H X
  simpa only [Finset.sum_apply,ext_res g hX,sliceLevelProjection,LinearMap.comp_apply] using h

private theorem finite_linear_kernel {B : Type*} [Fintype B] [DecidableEq B]
    (P : (B → ℝ) →ₗ[ℝ] (B → ℝ)) (g : B → ℝ) (z : B) :
    P g z = ∑ y, g y*P (fun t => if t = y then 1 else 0) z := by
  have hG : g = ∑ y, g y • (fun t => if t = y then (1 : ℝ) else 0) := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq]
    simp
  have H := congrArg (fun f => P f z) hG
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H

private theorem level_of_projected_finite_sum {n k j : ℕ} {B : Type*} [Fintype B]
    (w : B → ℝ) (f : B → Row n → ℝ)
    (hf : ∀ b, Last.Level (univ : Row n) k j (f b)) :
    Last.Level (univ : Row n) k j (fun X => ∑ b, w b*f b X) := by
  let I := (univ : Row n)
  let g (X : Row n) := ∑ b, w b*f b X
  have he : res I k g = ∑ b, w b • res I k (f b) := by
    ext X
    simp only [res_apply,g,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  have H : res I k g ∈ Last.Lev.L I k j := by
    rw [he]
    exact Submodule.sum_mem _ (fun b _ => (L I k j).smul_mem _ (level_mem (hf b)))
  obtain ⟨⟨v,hv⟩,ho⟩ := mem_level H
  refine ⟨⟨v,fun X hX => (ext_res g hX).symm.trans (hv X hX)⟩,?_⟩
  intro J hJ hJi
  exact (sum_congr rfl (fun X hX => (ext_res g (mem_filter.mp hX).1).symm)).trans (ho J hJ hJi)

/-- Every two-part slice function decomposes into pure bidegrees by
applying the two canonical slice projections. -/
theorem product_slice_bidegree_decomposition {n m k l : ℕ} (F : Row n → Row m → ℝ) :
    ∃ G : ℕ → ℕ → Row n → Row m → ℝ,
      (∀ i j V, Last.Level (univ : Row n) k i (fun U => G i j U V)) ∧
      (∀ i j U, Last.Level (univ : Row m) l j (G i j U)) ∧
      ∀ U ∈ slice n k, ∀ V ∈ slice m l,
        F U V = ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), G i j U V := by
  classical
  let f (i : ℕ) (U : Row n) (V : Row m) := sliceLevelProjection n k i (fun X => F X V) U
  let G i j (U : Row n) (V : Row m) := sliceLevelProjection m l j (f i U) V
  refine ⟨G,?_,fun i j U => slice_projection_level (i := j) (f i U),?_⟩
  · intro i j V
    let w (Y : Row m) := sliceLevelProjection m l j (fun W => if W = Y then 1 else 0) V
    have h : (fun U => G i j U V) = fun U => ∑ Y, w Y*f i U Y := by
      funext U
      exact (finite_linear_kernel (sliceLevelProjection m l j) (f i U) V).trans
        (sum_congr rfl (fun Y _ => mul_comm _ _))
    rw [h]
    exact level_of_projected_finite_sum w (fun Y U => f i U Y) (fun Y =>
      slice_projection_level (i := i) (fun U => F U Y))
  · intro U hU V hV
    have h (i : ℕ) : (∑ j ∈ range (l+1), G i j U V) = f i U V :=
      slice_projection_sum (f i U) V hV
    simp only [h]
    exact (slice_projection_sum (fun U => F U V) U hU).symm

end WindowRanks
