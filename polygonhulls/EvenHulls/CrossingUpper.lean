module

public import EvenHulls.Common
public import EvenHulls.CrossingScale
public import EvenHulls.Star
public import EvenHulls.CloneTriple
public import EvenHulls.CloneGrid
public import EvenHulls.CutsGrid
public import EvenHulls.CellArea
public import EvenHulls.Extrude

@[expose] public section
noncomputable section
namespace EvenHulls
open MeasureTheory Finset
open scoped Pointwise

theorem Crossing.normalized_width {m : ℕ} (hm : 4 ≤ m) (K : Set Point)
    (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    volume.real (K + cell m (radius m) 0 (-alpha m)) =
      volume.real K + cellArea m +
        ∑ i ∈ range m, volume.real ((fun x => det (pathEdge m i) x) '' K) := by
  rw [← normalized_area hm (-alpha m),cell_zono hm (radius_pos hm)]
  exact (area_generators hk hc hn _ (pathEdge m) m).2.2.2

/-- Every attainable ratio is bounded by the normalized objective of
either a star or a triangle of grid steps. -/
theorem normalized_upper {m s : ℕ} (hm : 4 ≤ m) {z : ℝ} (hz : z ∈ values m (s+1)) :
    ∃ (l : ℕ) (v : Fin s → Point) (a b : Fin s → ℕ) (T : Finset (Fin s)) (d : Fin s → ℕ),
      0 < l ∧ (∀ e, v e ∈ grid m 0 0) ∧
      (∀ i, a i ≤ b i ∧ b i < l) ∧ (∀ i ∈ T, a i < b i ∧ 0 < d i) ∧
      (∑ i ∈ T, d i) ≤ s ∧
      z ≤ 1 + gapObjective l (gridSupport m) (gapTotal T d
        (fun i => gapAtom (a i) (b i) (v i))) / cellArea m ∧
      ((∃ g, ∀ i ∈ T, g = a i ∨ g = b i) ∨
       (∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, a i = a j ∧ b i = a k ∧ b j = b k ∧
        ∀ w ∈ T, w = i ∨ w = j ∨ w = k)) := by
  obtain ⟨p,l,x,v,a,b,T,d,hz',hl,hx,_,hhull,hv,hab,ht,hd,hbound,hshape⟩ :=
    normalized_clone hm hz (gridSupport m) (cell_support_linear (gridSupport_attained hm))
  refine ⟨l,v,a,b,T,d,hl,hv,hab,ht,hd,?_,hshape⟩
  have hwidth := Fan.path_width_upper hm (x := p ∘ x) hl (congrArg p hx) hhull
  have hk := (Set.finite_range p).isCompact_convexHull ℝ
  have hn : (convexHull ℝ (Set.range p)).Nonempty :=
    Set.range_nonempty p |>.mono (subset_convexHull ℝ _)
  have ha := cellArea_pos hm
  rw [hz',Crossing.normalized_width hm _ hk (convex_convexHull ℝ _) hn,normalized_area hm]
  rw [← div_self ha.ne', ← add_div,div_le_div_iff_of_pos_right ha]
  simp only [Function.comp_apply] at hwidth
  rw [add_comm _ (cellArea m),add_assoc,add_comm (volume.real _)]
  exact add_le_add le_rfl ((add_le_add hwidth le_rfl).trans hbound)

/-- The star case is discharged by the discrete score maximization. -/
theorem upper_or_triangle {m s : ℕ} (hm : 4 ≤ m) {z : ℝ} (hz : z ∈ values m (s+1))
    {q : ℝ} (hq : IsGreatest (scores m s) q) :
    z ≤ 1 + (base m * s + q) / cellArea m ∨
    ∃ (l : ℕ) (v : Fin s → Point) (a b : Fin s → ℕ) (T : Finset (Fin s)) (d : Fin s → ℕ),
      0 < l ∧ (∀ e, v e ∈ grid m 0 0) ∧
      (∀ i, a i ≤ b i ∧ b i < l) ∧ (∀ i ∈ T, a i < b i ∧ 0 < d i) ∧
      (∑ i ∈ T, d i) ≤ s ∧
      z ≤ 1 + gapObjective l (gridSupport m) (gapTotal T d
        (fun i => gapAtom (a i) (b i) (v i))) / cellArea m ∧
      ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, a i = a j ∧ b i = a k ∧ b j = b k ∧
        ∀ w ∈ T, w = i ∨ w = j ∨ w = k := by
  obtain ⟨l,v,a,b,T,d,hl,hv,hab,ht,hd,hbound,hshape⟩ := normalized_upper hm hz
  rcases hshape with ⟨g,hg⟩ | h
  · have he := gap_star hm (gridSupport_attained hm) (gridSupport_step hm) hab hv ht hd hg hq
    exact .inl (hbound.trans (add_le_add le_rfl (div_le_div_of_nonneg_right he (cellArea_pos hm).le)))
  · exact .inr ⟨l,v,a,b,T,d,hl,hv,hab,ht,hd,hbound,h⟩


/-- The remaining comparison concerns three spokes with positive integer
lengths, on the prescribed grid. -/
def GridTripleBound (m s : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a+b+c ≤ s →
    ∀ u ∈ grid m 0 0, ∀ v ∈ grid m 0 0, ∀ w ∈ grid m 0 0,
      let x := (a : ℝ) • u
      let y := (b : ℝ) • v
      let z := (c : ℝ) • w
      ∃ t ∈ scores m (a+b+c),
        det (x-y) (y-z)/2 + gridSupport m (x-y) + gridSupport m (y-z) + gridSupport m (z-x) ≤
          base m * ↑(a+b+c) + t

theorem upper_of_grid_triples {m s : ℕ} (hm : 4 ≤ m) (ht : GridTripleBound m s)
    {q : ℝ} (hq : IsGreatest (scores m s) q)
    {z : ℝ} (hz : z ∈ values m (s+1)) :
    z ≤ 1 + (base m * s + q) / cellArea m := by
  rcases upper_or_triangle hm hz hq with h | ⟨l,v,a,b,T,d,_,hv,hab,hT,hd,hbound,
    i,hi,j,hj,k,hk,h₁,h₂,h₃,he⟩
  · exact h
  have hzero : gridSupport m 0 = 0 := by simp [gridSupport,dot]
  obtain ⟨A,B,C,hA,hB,hC,hs,u,hu,w,hw,r,hr,hval⟩ :=
    gap_triple hm hzero hab hv hT hi hj hk h₁ h₂ h₃ he
  have hlen := hs.trans_le hd
  obtain ⟨t,⟨counts,hc,ht'⟩,hscore⟩ := ht A B C hA hB hC hlen u hu w hw r hr
  have hpad := score_extend hm counts (hc.trans_le hlen) hq
  rw [hc,← ht'] at hpad
  exact hbound.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (hval.trans_le (hscore.trans hpad)) (cellArea_pos hm).le))

/-- Combining the upper reduction with the sorted construction leaves
only the numerical comparison for three grid spokes. -/
theorem maximum_of_grid_triples {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    (ht : GridTripleBound m (n-1)) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) := by
  obtain ⟨q,hq⟩ := scores_max (m := m) (by omega) (n-1)
  obtain ⟨r,hr,hl⟩ := sorted_values hm hq (normalized_area hm _) (Crossing.normalized_width hm)
  rw [Nat.sub_add_cancel hn] at hr
  have upper (z : ℝ) (hz : z ∈ values m n) :
      z ≤ 1 + (base m * (n-1 : ℕ) + q) / cellArea m :=
    upper_of_grid_triples hm ht hq (by rwa [Nat.sub_add_cancel hn])
  exact ⟨q,hq,(le_antisymm (upper r hr) hl) ▸ hr,fun {z} hz => upper z hz⟩

end EvenHulls
