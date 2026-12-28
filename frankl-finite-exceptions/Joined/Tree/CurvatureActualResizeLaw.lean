module

public import Joined.CentralPairConditionalFirst
public import Joined.CentralResidualMoments
public import Joined.DisjointPrivateResize
public import Joined.PrefixResizeLaw

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The rank-resize law is exactly the distribution of reading the
new prefixes after completing both private orders at the center. -/
theorem curvature_central_fiber_resize {a : Parameters} {b : Split a}
    (hI : b.K ≤ b.m) (hO : b.g ≤ b.N) {k l : ℕ} (hk : k ≤ b.m) (hl : l ≤ b.N)
    (U : Row b.m) (V : Row b.N) (hU : U.card = b.K) (hV : V.card = b.g)
    (G : Row b.m → Row b.N → ℝ) :
    (𝔼 p ∈ centralOrderFiber b U V, G (orderedPrefix p.1 k) (orderedPrefix p.2 l)) =
      disjointPrefixResize b.K b.g k l G U V := by
  have hS : centralOrderFiber b U V =
      (univ.filter fun e => orderedPrefix e b.K = U) ×ˢ (univ.filter fun e => orderedPrefix e b.g = V) := by
    ext e
    simp only [centralOrderFiber,mem_filter,mem_univ,true_and,mem_product]
  rw [hS,expect_product]
  unfold disjointPrefixResize
  simp only [Last.Lev.realExpect]
  have eI (f : Row b.m → ℝ) :
      (𝔼 e ∈ univ.filter (fun e => orderedPrefix e b.K = U), f (orderedPrefix e k)) =
        𝔼 X ∈ prefixResizeRows b.K k U, f X := by
    rw [order_prefix_resize_uniform hI hk U hU f]
    simp only [prefixResizeRows]
    split_ifs <;> rfl
  have eO (f : Row b.N → ℝ) :
      (𝔼 e ∈ univ.filter (fun e => orderedPrefix e b.g = V), f (orderedPrefix e l)) =
        𝔼 X ∈ prefixResizeRows b.g l V, f X := by
    rw [order_prefix_resize_uniform hO hl V hV f]
    simp only [prefixResizeRows]
    split_ifs <;> rfl
  rw [expect_congr rfl (fun e _ => eO (G (orderedPrefix e k)))]
  exact eI (fun X => 𝔼 Y ∈ prefixResizeRows b.g l V, G X Y)

/-- Identify the exact two-order continuation read with the
two independent prefix resizes on disjoint central rows. -/
theorem curvature_central_pair_actual_resize {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    {k l k' l' : ℕ} (hk : k ≤ b.m) (hl : l ≤ b.N) (hk' : k' ≤ b.m) (hl' : l' ≤ b.N)
    (F : Row b.m → Row b.N → Row b.m → Row b.N → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b, F (orderedPrefix o.1.1 k) (orderedPrefix o.1.2 l)
      (orderedPrefix o.2.1 k') (orderedPrefix o.2.2 l')) =
      disjointRankMean b.K b.g b.K b.g (fun U V X Y =>
        disjointPrefixResize b.K b.g k l (fun A B =>
          disjointPrefixResize b.K b.g k' l' (F A B) X Y) U V) := by
  rw [central_pair_conditioned_first hm hI hO (fun o p =>
    F (orderedPrefix o.1 k) (orderedPrefix o.2 l) (orderedPrefix p.1 k') (orderedPrefix p.2 l'))]
  unfold disjointRankMean
  simp only [Last.Lev.realExpect]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV =>
    expect_congr rfl fun X hX => expect_congr rfl fun Y hY => ?_
  have h₁ := (mem_powersetCard.mp hU).2
  have h₂ := (mem_powersetCard.mp hV).2
  have h₃ := (mem_powersetCard.mp hX).2
  have h₄ := (mem_powersetCard.mp hY).2
  rw [expect_congr rfl (fun o _ => curvature_central_fiber_resize (by omega) (by omega) hk' hl' X Y h₃ h₄
    (F (orderedPrefix o.1 k) (orderedPrefix o.2 l)))]
  exact curvature_central_fiber_resize (by omega) (by omega) hk hl U V h₁ h₂ (fun A B => disjointPrefixResize b.K b.g k' l' (F A B) X Y)

end WindowTree
