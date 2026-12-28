module

public import Joined.Recover.EndCountPartition
public import Joined.Recover.SectionInputs
public import Joined.SectionLayout

@[expose] public section

open Finset Diffuse

namespace Window.Recover

/-- The middle-prefix statistic is preserved by splitting off the two ends. -/
theorem section_midCount_split {s : Sequence} (σ : SectionSpec s) (i j : ℕ)
    (hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n) (hj : j ≤ σ.middle i) (X : Row (s.params i).n) :
    countPrefix (X.map (sectionLayout hEnds).symm.toEmbedding).toRight j =
      σ.midCount i j X := by
  classical
  let e := sectionLayout hEnds
  unfold countPrefix SectionSpec.midCount
  apply Finset.card_bij (fun y _ => e (Sum.inr y))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_toRight, Finset.mem_map, Equiv.toEmbedding_apply] at hy
    obtain ⟨⟨x, hx, he⟩, hy⟩ := hy
    have ex : e (Sum.inr y) = x := (e.symm_apply_eq.mp he).symm
    rw [Finset.mem_filter, ex]
    refine ⟨hx, ?_⟩
    rw [← ex, sectionLayout_middle]
    omega
  · intro a _ b _ hab
    exact Sum.inr.inj (e.injective hab)
  · intro x hx
    obtain ⟨hx, hlo, hhi⟩ := Finset.mem_filter.mp hx
    cases h : e.symm x with
    | inl a =>
      have hx' : x = e (Sum.inl a) := e.symm_apply_eq.mp h
      let u := sectionEndEquiv (σ.B i) (s.params i).r a
      have ha : (sectionEndEquiv (σ.B i) (s.params i).r).symm u = a :=
        (sectionEndEquiv (σ.B i) (s.params i).r).symm_apply_apply a
      have hlast : (e (Sum.inl a)).val < σ.B i*(s.params i).r ∨
          (s.params i).n-σ.B i*(s.params i).r ≤ (e (Sum.inl a)).val := by
        rcases hu : u.1 with _ | _
        · rw [← ha, show u = (false, u.2) from Prod.ext hu rfl]
          exact Or.inl (by rw [sectionLayout_left]; exact u.2.isLt)
        · rw [← ha, show u = (true, u.2) from Prod.ext hu rfl]
          rw [sectionLayout_right]
          exact Or.inr (by have := u.2.isLt; omega)
      have hend : 2*σ.B i*(s.params i).r = σ.B i*(s.params i).r + σ.B i*(s.params i).r := by ring
      rw [← hx'] at hlast
      unfold SectionSpec.middle at hj
      rw [hend] at hj
      omega
    | inr y =>
      have hx' : x = e (Sum.inr y) := e.symm_apply_eq.mp h
      refine ⟨y, ?_, hx'.symm⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_toRight.mpr (Finset.mem_map.mpr ⟨x, hx, h⟩), ?_⟩
      rw [hx', sectionLayout_middle] at hhi
      omega

/-- A label is in a given end cell exactly when the split layout assigns
it to that cell. -/
theorem section_layout_endCell {n B r : ℕ} (hEnds : 2*B*r ≤ n) (hr : 0 < r)
    (c : EndCell B) (z : Fin (2*B*r) ⊕ Fin (n-2*B*r)) :
    sectionLayout hEnds z ∈ endCell r B c ↔
      ∃ u, z = Sum.inl u ∧ sectionLabelCell hr (sectionEndEquiv B r) u = c := by
  classical
  have hB : 0 < B := by
    by_contra! h
    have he : B = 0 := by omega
    subst B
    exact Fin.elim0 c.2
  have hcut : endCut r B (c.2.val+1) ≤ B*r := by
    rw [← endCut_last (r := r) hB]
    exact endCut_monotone r B (by have := c.2.isLt; omega)
  have hEnds' : 2*(B*r) ≤ n := by convert hEnds using 1 <;> ring
  simp only [endCell, mem_filter, mem_univ, true_and]
  cases z with
  | inr y =>
    have hy := y.isLt
    have hmul : 2*B*r = 2*(B*r) := by ring
    have hdist : B*r ≤ endLabel n c.1 (sectionLayout hEnds (Sum.inr y)) := by
      cases c.1 <;> simp only [endLabel, Bool.false_eq_true, ite_false, ite_true,
        sectionLayout_middle] <;> omega
    change _ ∧ endLabel n c.1 (sectionLayout hEnds (Sum.inr y)) < _ ↔ _
    simp only [Sum.inr_ne_inl, false_and, exists_false]
    exact iff_false_intro (fun h => (not_lt_of_ge (hcut.trans hdist)) h.2)
  | inl u =>
    let a := sectionEndEquiv B r u
    have hu : (sectionEndEquiv B r).symm a = u := (sectionEndEquiv B r).symm_apply_apply u
    have ha := a.2.isLt
    simp only [Sum.inl.injEq, exists_eq_left']
    change _ ∧ _ ↔ (a.1, sectionCellIndex hr a.2) = c
    rcases c with ⟨side,cell⟩
    change endCut r B (cell.val+1) ≤ B*r at hcut
    have hfar : B*r ≤ n-1-a.2.val := by omega
    change _ ∧ _ ↔ (a.1, sectionCellIndex hr a.2) = (side,cell)
    rcases hside : a.1 with _ | _ <;> cases side
    · have he : (sectionLayout hEnds (Sum.inl u)).val = a.2.val := by
        rw [← hu, show a = (false,a.2) from Prod.ext hside rfl, sectionLayout_left]
      simpa only [endLabel, Bool.false_eq_true, ite_false, he, hside, Prod.mk.injEq, true_and,
        sectionCellBoundary,endCut] using (sectionCellIndex_boundary hr a.2 cell).symm
    · have he : (sectionLayout hEnds (Sum.inl u)).val = a.2.val := by
        rw [← hu, show a = (false,a.2) from Prod.ext hside rfl, sectionLayout_left]
      simp only [endLabel, ite_true, he, Prod.mk.injEq, Bool.false_eq_true, false_and]
      exact iff_false_intro (fun h => (not_lt_of_ge (hcut.trans hfar)) h.2)
    · have he : (sectionLayout hEnds (Sum.inl u)).val = n-1-a.2.val := by
        rw [← hu, show a = (true,a.2) from Prod.ext hside rfl, sectionLayout_right]
      simp only [endLabel, Bool.false_eq_true, ite_false, he, Prod.mk.injEq,
        Bool.true_eq_false, false_and]
      exact iff_false_intro (fun h => (not_lt_of_ge (hcut.trans hfar)) h.2)
    · have he : (sectionLayout hEnds (Sum.inl u)).val = n-1-a.2.val := by
        rw [← hu, show a = (true,a.2) from Prod.ext hside rfl, sectionLayout_right]
      have hrev : n-1-(n-1-a.2.val) = a.2.val := by omega
      simpa only [endLabel, ite_true, he, hrev, hside, Prod.mk.injEq, true_and,
        sectionCellBoundary,endCut] using (sectionCellIndex_boundary hr a.2 cell).symm

theorem section_endCounts_split {n B r : ℕ} (hEnds : 2*B*r ≤ n) (hr : 0 < r)
    (X : Row n) (c : EndCell B) :
    (sectionCounts (sectionLabelCell hr (sectionEndEquiv B r))
      (X.map (sectionLayout hEnds).symm.toEmbedding).toLeft c).val = endCounts r B X c := by
  classical
  let e := sectionLayout hEnds
  let label := sectionLabelCell hr (sectionEndEquiv B r)
  change (((X.map e.symm.toEmbedding).toLeft).filter fun u => label u = c).card =
    (X ∩ endCell r B c).card
  apply Finset.card_bij (fun u _ => e (Sum.inl u))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_toLeft, Finset.mem_map, Equiv.toEmbedding_apply] at hu
    obtain ⟨⟨x,hx,he⟩, hc⟩ := hu
    refine Finset.mem_inter.mpr ⟨?_, (section_layout_endCell hEnds hr c _).mpr ⟨u,rfl,hc⟩⟩
    rwa [show e (Sum.inl u) = x from (e.symm_apply_eq.mp he).symm]
  · intro u _ v _ h
    exact Sum.inl.inj (e.injective h)
  · intro x hx
    obtain ⟨hx, hc⟩ := Finset.mem_inter.mp hx
    have hmem : e (e.symm x) ∈ endCell r B c := by simpa only [Equiv.apply_symm_apply] using hc
    obtain ⟨u, he, hu⟩ := (section_layout_endCell hEnds hr c (e.symm x)).mp hmem
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_toLeft.mpr ?_,hu⟩, ?_⟩
    · exact Finset.mem_map.mpr ⟨x,hx,he⟩
    · exact (e.symm_apply_eq.mp he).symm

/-- Widen each retained count to the finite range used in diffuse. -/
def section_widenType {B r : ℕ} (h : 4*B ≤ 2*B*r) :
    EndType B → SectionCellType B r :=
  Option.map fun z j => Fin.castLE (Nat.succ_le_succ h) (z j)

theorem section_widenType_injective {B r : ℕ} (h : 4*B ≤ 2*B*r) :
    Function.Injective (section_widenType h) := by
  intro u v huv
  cases u <;> cases v <;> simp_all only [section_widenType, Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq]
  funext c
  exact Fin.ext (congrArg (fun z => (z c).val) huv)

theorem section_rowType_split {n B r : ℕ} (hEnds : 2*B*r ≤ n) (hr : 0 < r)
    (h : 4*B ≤ 2*B*r) (X : Row n) :
    sectionRowType (sectionLabelCell hr (sectionEndEquiv B r))
      (X.map (sectionLayout hEnds).symm.toEmbedding).toLeft =
      section_widenType h (rowEndType r B X) := by
  classical
  let U := (X.map (sectionLayout hEnds).symm.toEmbedding).toLeft
  let cell := sectionLabelCell hr (sectionEndEquiv B r)
  have hCount (c : EndCell B) : (sectionCounts cell U c).val = endCounts r B X c :=
    section_endCounts_split hEnds hr X c
  have hSize : (∑ c, endCounts r B X c) = U.card := by
    simpa only [hCount] using sectionCounts_sum cell U
  change sectionRowType cell U = section_widenType h (rowEndType r B X)
  unfold sectionRowType rowEndType encodeEndCounts
  by_cases hcap : 4*B < U.card
  · have hMany : ¬ (∑ c, endCounts r B X c) ≤ 4*B := by
      rw [hSize]
      exact not_le_of_gt hcap
    rw [ite_eq_left hcap, dite_eq_right hMany]
    rfl
  · have hFew : (∑ c, endCounts r B X c) ≤ 4*B := by
      rw [hSize]
      exact le_of_not_gt hcap
    rw [ite_eq_right hcap, dite_eq_left hFew]
    congr 1
    funext c
    exact Fin.ext (hCount c)

end Window.Recover
