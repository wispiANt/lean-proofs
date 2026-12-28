module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Finite prefix-price alternative. A failure of a common low-score
price gives a convex combination with every prefix score above the
specified lower margin. -/
theorem prefix_price_alternative {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (f : ι → κ → ℝ) (η : ℝ) :
    (∃ π : κ → ℝ, (∀ j, 0 ≤ π j) ∧ (∑ j, π j) = 1 ∧ ∀ i, ∑ j, π j*f i j ≤ η) ∨
      ∃ x ∈ convexHull ℝ (Set.range f), ∀ j, η ≤ x j := by
  classical
  let S := convexHull ℝ (Set.range f)
  let T : Set (κ → ℝ) := {x | ∀ j, η ≤ x j}
  by_cases h : ∃ x ∈ S, x ∈ T
  · exact Or.inr h
  · have hSc : Convex ℝ S := convex_convexHull ℝ _
    have hSk : IsCompact S := (Set.finite_range f).isCompact_convexHull ℝ
    have hTc : Convex ℝ T := by
      intro x hx y hy a b ha hb hab
      change ∀ j, η ≤ a*x j+b*y j
      intro j
      have hx' : η ≤ x j := hx j
      have hy' : η ≤ y j := hy j
      calc
        η = a*η+b*η := by rw [← add_mul,hab,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    have hTk : IsClosed T := by
      have he : T = ⋂ j : κ, {x : κ → ℝ | η ≤ x j} := by ext x; simp [T]
      rw [he]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have hDis : Disjoint S T := Set.disjoint_left.mpr (fun x hx ht => h ⟨x,hx,ht⟩)
    obtain ⟨F,u,v,hU,hUV,hV⟩ := geometric_hahn_banach_compact_closed hSc hSk hTc hTk hDis
    let base : κ → ℝ := fun _ => η
    have hbase : base ∈ T := fun _ => le_rfl
    let c (j : κ) := F (Pi.single j 1)
    have hc (j : κ) : 0 ≤ c j := by
      by_contra! hn
      let t := (F base-v+1)/(-c j)
      have ht : 0 ≤ t := div_nonneg (by linarith [hV _ hbase]) (by linarith)
      have hline : base + t • (Pi.single j 1 : κ → ℝ) ∈ T := by
        intro k
        change η ≤ η+t*(Pi.single j 1 : κ → ℝ) k
        by_cases hk : k=j
        · subst k; simpa using ht
        · simp [Pi.single_eq_of_ne hk]
      have hh := hV _ hline
      rw [map_add,map_smul] at hh
      change v < F base+t*c j at hh
      have he : t*(-c j)=F base-v+1 := div_mul_cancel₀ _ (by linarith)
      linarith only [hh,he]
    have hF (x : κ → ℝ) : F x = ∑ j, x j*c j := by
      have he : (∑ j : κ, x j • (Pi.single j 1 : κ → ℝ)) = x := by
        ext k
        rw [Finset.sum_apply,Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
      calc
        F x = F (∑ j : κ, x j • (Pi.single j 1 : κ → ℝ)) := congrArg F he.symm
        _ = ∑ j, x j*c j := by
          rw [map_sum]
          apply sum_congr rfl
          intro j _
          rw [map_smul]
          rfl
    let Z := ∑ j, c j
    have hZ : 0 < Z := by
      by_contra! hZ'
      have hzero : ∀ j, c j=0 := by
        intro j
        have h := single_le_sum (f := c) (fun j _ => hc j) (mem_univ j)
        exact le_antisymm (h.trans hZ') (hc j)
      have hFB : F base=0 := by rw [hF]; simp [hzero]
      obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      have hFi : F (f i)=0 := by rw [hF]; simp [hzero]
      have hi : f i ∈ S := subset_convexHull ℝ _ (Set.mem_range_self i)
      linarith only [hUV,hV _ hbase,hU _ hi,hFB,hFi]
    let π (j : κ) := c j/Z
    left
    refine ⟨π,fun j => div_nonneg (hc j) hZ.le,?_,?_⟩
    · unfold π
      rw [← sum_div]
      exact div_self hZ.ne'
    · intro i
      have hi : f i ∈ S := subset_convexHull ℝ _ (Set.mem_range_self i)
      have hh := (hU _ hi).trans (hUV.trans (hV _ hbase))
      rw [hF,hF] at hh
      change ∑ j, f i j*c j < ∑ j, η*c j at hh
      rw [← mul_sum] at hh
      calc
        _ = (∑ j, f i j*c j)/Z := by rw [sum_div]; exact sum_congr rfl fun j _ => by unfold π; ring
        _ ≤ _ := (div_le_iff₀ hZ).mpr hh.le

end Window.Recover
