module

public import Fusible.ExactOmegaRightGap
public import Fusible.OmegaRightGapObstruction
public import Fusible.InfiniteRankReduction

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos)
noncomputable section

/-- At the next infinite-rank point after an accumulation, it suffices
to find one infinite-rank reference within the doubled source gap. -/
def ClusterSuccessorComparison : Prop := ∀ {x v y : ℚ} {n : ℕ},
  3<x → IsFusible v → Theorem6.edge v n≤y → y<x → x<Theorem6.edge v (n+1) →
  ExactOmega x → InfiniteLeftAccumulation y → InfiniteLeftAccumulation (ref y v n) →
  (∀ z, y<z → z<x → ¬InfiniteLeftRank z) →
  ∃ z, ref y v n<z ∧ z≤ref x v n ∧ InfiniteLeftRank z

theorem strict_window_least_grid_pair {x v : ℚ} {n : ℕ} (fx : IsFusible x)
    (fv : IsFusible v) (v1 : 1≤v) (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1)) :
    ∃ k, LeastGrid x (k+1) ∧ LeastGrid (ref x v n) k := by
  classical
  let c := sj v (n+1)
  let d := max (hmax x) (hmax c)
  have gx : EnxLimit.Grid x d := gridF fx (le_max_left _ _)
  have gc : EnxLimit.Grid c d := gridF (sj_fus fv _).1 (le_max_right _ _)
  have eq := (Theorem6.window_fusion lo.le hi).2
  change (c+ref x v n+1)/2=x at eq
  have g : EnxLimit.Grid (ref x v n) d := by
    convert gSub (gSub (gAdd gx gx) (gOne d)) gc using 1
    linarith
  let ex : ∃ d, EnxLimit.Grid (ref x v n) d := ⟨d,g⟩
  let k := Nat.find ex
  have gr : LeastGrid (ref x v n) k := ⟨Nat.find_spec ex,fun j h => Nat.find_min ex h⟩
  have pos := (ref_scale_and_lower fv v1 lo hi gr.1).1
  have e : StrictRankEdge (ref x v n) x := ⟨v,n,fv,v1,lo,hi,rfl⟩
  obtain ⟨gk,nk⟩ := e.exact_grid_step gr.1 (gr.2 _ (by omega))
  exact ⟨k,⟨gk,fun j lt g => nk (gUp g (by omega))⟩,gr⟩

private theorem comparison_affine (v x y : ℚ) (n : ℕ) :
    ref y v n=ref x v n+2*(y-x) := by unfold ref partner; ring

theorem cluster_successor_comparison_iff_reflection :
    ClusterSuccessorComparison ↔ ∀ x, StrictOmegaPreservedAt x := by
  constructor
  · intro compare
    by_contra failed
    obtain ⟨x,v,n,ex,fv,lo,hi,notRank,early,_⟩ := first_strict_omega_failure_reduction failed
    have high : 3<x := by
      by_contra! smaller
      have ih : IH x := fun y fy yx => good_first_band ⟨y,fy⟩ (by linarith)
      exact notRank (fun i => rank_push_reference fv ih i lo hi le_rfl (ex.1 i))
    have v2 := Band.base_ge_two (Theorem6.iv_of_edges fv lo.le hi) high.le
    obtain ⟨k,gp,gr⟩ := strict_window_least_grid_pair (ex.1 0) fv (by linarith) lo hi
    have prior : EarlierStrictOmegaTransfer x := fun {v y n} fv low top yx ry =>
      early y yx ry v n fv low top ry
    let y := x-bit (k+1)
    obtain ⟨ya,ra⟩ := first_omega_failure_predecessors_accumulate prior ex high fv lo hi gp gr notRank
    have dist : ref y v n=ref x v n-bit k := by
      rw [comparison_affine v x y n]
      dsimp only [y]
      rw [Theorem6.bit_succ]; ring
    have yx : y<x := sub_lt_self _ (bit_pos _)
    have empty : ∀ t, y<t → t<x → ¬InfiniteLeftRank t := fun _ => exact_omega_open_left_cell_empty ex gp
    have lower : Theorem6.edge v n≤y := by
      by_contra! before
      apply empty _ before lo
      have edge0 := (Theorem6.edge_strict v).monotone (Nat.zero_le n)
      rw [Theorem6.edge_zero] at edge0
      intro i
      by_contra no
      exact finite_rank_not_bottom (by linarith : 2≤Theorem6.edge v n) no ⟨v,n,fv,rfl⟩
    obtain ⟨z,baseZ,topZ,marked⟩ := compare high fv lower yx hi ex ya (dist.symm ▸ ra) empty
    rcases topZ.eq_or_lt with eq|zh
    · exact notRank (eq ▸ marked)
    · let t := x+(z-ref x v n)/2
      have eq : ref t v n=z := by rw [comparison_affine v x t n]; dsimp [t]; ring
      have yt : y<t := by rw [comparison_affine v x y n] at baseZ; dsimp [t]; linarith
      have tx : t<x := by dsimp [t]; linarith
      exact empty _ yt tx (strict_reference_pulls_infinite_rank fv (lower.trans_lt yt) (tx.trans hi) (eq.symm ▸ marked))
  · intro all x v y n _ fv low yx hi ex _ _ _
    exact ⟨ref x v n,by rw [comparison_affine v y x n]; linarith,le_rfl,
      all x v n fv (low.trans_lt yx) hi ex.1⟩

/-- The two remaining comparisons concern the ordinary height at an
infinite-rank accumulation and the gap to the next infinite-rank point. -/
theorem cluster_successor_and_height_iff_catalog :
    (ClusterSuccessorComparison ∧ InfiniteAccumulationHeightStep) ↔ PartnerMembership := by
  constructor
  · rintro ⟨gaps,heights⟩
    apply exact_omega_reflection_and_accumulation_height_iff_catalog.mp
    exact ⟨fun x _ => cluster_successor_comparison_iff_reflection.mp gaps x,heights⟩
  · intro full
    obtain ⟨exactCase,heights⟩ := exact_omega_reflection_and_accumulation_height_iff_catalog.mpr full
    exact ⟨cluster_successor_comparison_iff_reflection.mpr
      (strict_omega_preservation_iff_exact.mpr exactCase),heights⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cluster_successor_comparison_iff_reflection
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cluster_successor_and_height_iff_catalog
