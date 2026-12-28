module

public import Joined.Tree.DesignatedAveragedVarying
public import Joined.Tree.DesignatedOppositeRoot

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Weighting the designations changes only the averaged subtree
means. The opposite-order root inequality holds at each realized
free split with its own holes and repeated labels. -/
theorem weighted_designated_opposite_root {Ω : Type*} {a : Parameters} {m N b₁ b₂ z₀ : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family) (hs : Shifted A.family)
    (σ : Ω → Fin m ↪ Fin a.n) (τ : Ω → Fin N ↪ Fin a.n)
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y)
    (holes repeats : Ω → Row a.n)
    (hR : ∀ u ∈ S, Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (repeats u))
    (hcover : ∀ u ∈ S, (univ : Row a.n) \ holes u ⊆ (univ.map (σ u) ∪ univ.map (τ u)) ∪ repeats u)
    (hwidth : m ≤ a.r*A.K+z₀) (hg : ∀ u ∈ S, N+z₀+2*(repeats u).card ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hr : b₁+b₂ = a.r) (hrow : A.K+A.g = a.d)
    (hbudget : ∀ u ∈ S, (holes u).card+A.J*b₁/A.q+A.J*b₂/A.q < a.t)
    (hsize₁ : 5*b₁ ≤ 3*a.r) (hsize₂ : 5*b₂ ≤ 3*a.r)
    (hR₁ : ∀ u ∈ S, 4*(repeats u).card ≤ b₁*A.g) (hR₂ : ∀ u ∈ S, 4*(repeats u).card ≤ b₂*A.g)
    (hr₁ : b₁ ≤ 4*b₂) (hr₂ : b₂ ≤ 4*b₁) (hML : 4*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N) (hrg : 8 ≤ a.r*A.g)
    (cap₁ cap₂ : Ω → AdjacentRankCap) :
    let E u := A.withOrders (σ u) (τ u)
    (∑ u ∈ S, w u*designatedSignedMean (E u) (repeats u) b₁ (cap₁ u))+
      (∑ u ∈ S, w u*designatedSignedMean (E u) (repeats u) b₂ (cap₂ u)) ≤ (z₀ : ℝ)-1 := by
  intro E
  rw [← sum_add_distrib]
  simp_rw [← mul_add]
  calc
    _ ≤ ∑ u ∈ S, w u*((z₀ : ℝ)-1) :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
        (designated_opposite_root_mean (E u) hD hs (hd u hu) (hsep u hu) (holes u) (repeats u)
          (hR u hu) (hcover u hu) hwidth (hg u hu) hz₀ hr hrow (hbudget u hu) hsize₁ hsize₂
          (hR₁ u hu) (hR₂ u hu) hr₁ hr₂ hML hMK hMg hI hO hrg (cap₁ u) (cap₂ u)) (hw u hu)
    _ = _ := by rw [← sum_mul,hn,one_mul]

end WindowTree
