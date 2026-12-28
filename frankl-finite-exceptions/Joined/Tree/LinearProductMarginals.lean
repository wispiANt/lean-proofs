module

public import Joined.Tree.LinearProductEnergy

@[expose] public section

universe u v w

open Finset LastTools Last.Lev WindowSlices
open scoped BigOperators

namespace WindowTree

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

private theorem projected_constant (I : Finset α) (k : ℕ) (hk : k ≤ I.card)
    (f : Finset α → ℝ) (X : Finset α) (hX : X ∈ I.powersetCard k) :
    labelProjection I k 0 f X = smean I k f := by
  rw [labelProjection,pr_apply,V_zero]
  simp only [zero_add,Submodule.starProjection_bot,zero_apply,sub_zero]
  rw [slice_constant_projection hk,ext_res _ hX]

private theorem labelProjection_expect {γ : Type w} (S : Finset γ) (I : Finset α) (k i : ℕ)
    (f : γ → Finset α → ℝ) (X : Finset α) :
    labelProjection I k i (fun Y => 𝔼 x ∈ S, f x Y) X =
      𝔼 x ∈ S, labelProjection I k i (f x) X := by
  let L : (Finset α → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj X).comp ((ext I k).comp ((pr I k i).comp (res I k)))
  change L (fun Y => 𝔼 x ∈ S, f x Y) = 𝔼 x ∈ S, L (f x)
  have he : (fun Y => 𝔼 x ∈ S, f x Y) = (S.card : ℝ)⁻¹ • ∑ x ∈ S, f x := by
    funext Y
    simp only [expect_eq_sum_div_card,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,inv_mul_eq_div]
  rw [he,map_smul,map_sum,expect_eq_sum_div_card]
  simp only [smul_eq_mul,inv_mul_eq_div]

/-- On the actual product slice the two degree-one components
are exactly the projections of its two marginal means. -/
theorem low_projection_actual_marginals {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (k l : ℕ)
    (hk : k ≤ I.card) (hl : l ≤ J.card)
    (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β)
    (hX : X ∈ I.powersetCard k) (hY : Y ∈ J.powersetCard l) :
    productLevel I J k l 1 0 f X Y =
      labelProjection I k 1 (fun U => smean J l (f U)) X ∧
    productLevel I J k l 0 1 f X Y =
      labelProjection J l 1 (fun V => smean I k (fun U => f U V)) Y := by
  constructor
  · simp only [productLevel,projected_constant J l hl _ Y hY]
  · rw [productLevel,projected_constant I k hk _ X hX]
    exact (labelProjection_expect (I.powersetCard k) J l 1 f Y).symm

set_option maxHeartbeats 650000 in
/-- A bound on normalized central score pairings gives the squared
linear energy required in the two-part repartition estimate. -/
theorem low_projection_central_score_bound {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (k l : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hkI : 2*k ≤ I.card) (hlJ : 2*l ≤ J.card)
    (f : Finset α → Finset β → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ (c : α → ℝ) (b : β → ℝ), (∑ x ∈ I,c x) = 0 → (∑ y ∈ J,b y) = 0 →
      (k : ℝ)/I.card*(∑ x ∈ I,(c x)^2) ≤ 1 →
      (l : ℝ)/J.card*(∑ y ∈ J,(b y)^2) ≤ 1 →
      |𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l,
        f X Y*((∑ x ∈ X,c x)+(∑ y ∈ Y,b y))| ≤ B) :
    lowPositiveEnergy I J k l 1 f ≤ 4*B^2 := by
  let u (X : Finset α) := smean J l (f X)
  let v (Y : Finset β) := smean I k (fun X => f X Y)
  have hI : (I.powersetCard k).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hJ : (J.powersetCard l).Nonempty := powersetCard_nonempty.mpr (by omega)
  have he : (positiveLevels k l).filter (fun uv => uv.1+uv.2 ≤ 1) = {(1,0),(0,1)} := by
    ext ⟨i,j⟩
    simp only [positiveLevels,mem_filter,mem_erase,mem_product,mem_range,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hn,_,_⟩,hij⟩
      have hp : i ≠ 0 ∨ j ≠ 0 := by
        by_contra! hz
        exact hn (Prod.ext hz.1 hz.2)
      omega
    · intro hp
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
  have h1 : poolSquareMean I J k l (productLevel I J k l 1 0 f) =
      smean I k (fun X => (labelProjection I k 1 u X)^2) := by
    unfold poolSquareMean smean
    refine expect_congr rfl fun X hx => ?_
    rw [← expect_const hJ ((labelProjection I k 1 u X)^2)]
    exact expect_congr rfl fun Y hy => congrArg (· ^ 2)
      (low_projection_actual_marginals I J k l (by omega) (by omega) f X Y hx hy).1
  have h2 : poolSquareMean I J k l (productLevel I J k l 0 1 f) =
      smean J l (fun Y => (labelProjection J l 1 v Y)^2) := by
    unfold poolSquareMean smean
    rw [expect_comm]
    refine expect_congr rfl fun Y hy => ?_
    rw [← expect_const hI ((labelProjection J l 1 v Y)^2)]
    exact expect_congr rfl fun X hx => congrArg (· ^ 2)
      (low_projection_actual_marginals I J k l (by omega) (by omega) f X Y hx hy).2
  have hU := normalized_linear_projection_energy I k hk hkI u B hB (by
    intro c hc hc'
    have hh := h c (fun _ => 0) hc (by simp) hc' (by simp)
    simpa only [u,smean,sum_const_zero,add_zero,expect_mul] using hh)
  have hV := normalized_linear_projection_energy J l hl hlJ v B hB (by
    intro b hb hb'
    have hh := h (fun _ => 0) b (by simp) hb (by simp) hb'
    simp only [sum_const_zero,zero_add] at hh
    rw [expect_comm] at hh
    simpa only [v,smean,expect_mul] using hh)
  unfold lowPositiveEnergy
  rw [he,sum_pair (by decide)]
  change poolSquareMean I J k l (productLevel I J k l 1 0 f) +
    poolSquareMean I J k l (productLevel I J k l 0 1 f) ≤ _
  rw [h1,h2]
  linarith only [hU,hV]

end WindowTree
