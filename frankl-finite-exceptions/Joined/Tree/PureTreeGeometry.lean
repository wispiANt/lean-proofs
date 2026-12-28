module

public import Joined.Tree.ActualTreeMeanDensity
public import Joined.Tree.SplitCutoffMean

@[expose] public section

open Finset Window WindowRanks

namespace WindowTree

theorem pure_tree_label_parts {a : Parameters} (v : Split a) (hm : v.m ≤ a.n) :
    let σ := rankPairInside v hm
    let τ := rankPairOutside v hm
    univ.map σ = initialSegment a.n v.m ∧
      univ.map τ = (initialSegment a.n v.m)ᶜ ∧
      StrictMono σ ∧ StrictMono τ ∧
      Disjoint (univ.map σ) (univ.map τ) ∧
      (∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y) ∧
      (univ \ ((univ.map σ) ∪ (univ.map τ))).card = 0 := by
  intro σ τ
  have hs : univ.map σ = initialSegment a.n v.m := map_orderEmbOfFin_univ ..
  have ht : univ.map τ = (initialSegment a.n v.m)ᶜ := map_orderEmbOfFin_univ ..
  refine ⟨hs,ht,?_,?_,?_,?_,?_⟩
  · exact (Finset.orderEmbOfFin _ _).strictMono
  · exact (Finset.orderEmbOfFin _ _).strictMono
  · rw [hs,ht]
    exact disjoint_compl_right
  · rw [hs,ht]
    intro x hx y hy
    have hx' : x.val < v.m := (mem_filter.mp hx).2
    have hy' : v.m ≤ y.val := by
      have h := mem_compl.mp hy
      exact Nat.le_of_not_gt (fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩))
    exact (hx'.trans_le hy')
  · rw [hs,ht,union_compl,sdiff_self]; rfl

/-- At the pure width the root budget fits in the unused inside width
and the outside order fits below the combined outside size. -/
theorem pure_tree_root_budget (a : Parameters) (K J q : ℕ)
    (hK : K ≤ a.d) (hm : width a K ≤ a.n)
    (htr : a.r ≤ 100*a.t) (hu : 0 ≤ a.u) (hr : q*q ≤ a.r)
    (hJ : 8 ≤ J) (hq : 1000*J < q) :
    let b := Split.pure a K
    let z₀ := J*a.r/q+1
    2 ≤ z₀ ∧ z₀ ≤ a.t ∧ b.N+z₀ ≤ a.r*b.g := by
  intro b z₀
  have hq₀ : 0 < q := by omega
  have hqr : q ≤ a.r := by exact (Nat.le_mul_of_pos_right q hq₀).trans hr
  have hJr : a.r ≤ J*a.r := Nat.le_mul_of_pos_left _ (by omega)
  have htwo : 2 ≤ z₀ := by
    have h : 1 ≤ J*a.r/q := (Nat.le_div_iff_mul_le hq₀).mpr (by simpa using hqr.trans hJr)
    dsimp only [z₀]
    omega
  have ht₀ : 0 < a.t := by omega
  have ht : z₀ ≤ a.t := by
    by_contra! hf
    have hs : a.t ≤ J*a.r/q := by dsimp only [z₀] at hf; omega
    have h₁ : a.t*q ≤ J*a.r := (Nat.le_div_iff_mul_le hq₀).mp hs
    have h₂ : J*a.r ≤ J*(100*a.t) := Nat.mul_le_mul_left _ htr
    have h₃ : J*(100*a.t) < a.t*q := by
      have hh : 100*J < q := by omega
      calc
        _ = (100*J)*a.t := by ring
        _ < q*a.t := Nat.mul_lt_mul_of_pos_right hh ht₀
        _ = _ := Nat.mul_comm ..
    exact (not_lt_of_ge (h₁.trans h₂)) h₃
  have hrd : a.n ≤ a.r*a.d := by
    unfold Parameters.u at hu
    exact_mod_cast (sub_nonneg.mp hu)
  have he : b.N+a.t ≤ a.r*b.g := by
    change a.n-width a K+a.t ≤ a.r*(a.d-K)
    rw [Nat.mul_sub_left_distrib]
    unfold width at hm ⊢
    omega
  exact ⟨htwo,ht,(Nat.add_le_add_left ht _).trans he⟩

end WindowTree
