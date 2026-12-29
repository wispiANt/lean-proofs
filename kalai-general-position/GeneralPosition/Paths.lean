module

public import GeneralPosition.Separate
public import GeneralPosition.Original
public import GeneralPosition.Anchors

@[expose] public section

open Finset
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)
  (P : Finset (Fin r)) (D : Finset (Point d)) (i : Fin r)

def rank (i : Fin r) := rowRank (f.A i)
def support (i : Fin r) := (f.X.finite_toSet.subset (f.pack.sub i)).toFinset

@[simp] theorem coe_support : (f.support i : Set (Point d)) = f.A i :=
  Set.Finite.coe_toFinset _

theorem row_exists : Nonempty (Row f.X f.x (f.support i)) := by
  have h : Support f.x ↑(f.support i) := by rw [coe_support]; exact f.pack.supp i
  have hs : f.support i ⊆ f.X := coe_subset.mp (by rw [coe_support]; exact f.pack.sub i)
  exact ⟨Classical.choice (h.chart f.gp hs),f.gp,hs,h⟩

def row := Classical.choice (f.row_exists i)

def Free (B : Fin r → Set (Point d)) (u : Point d) := ∀ j, u ∉ B j

def Witness (B : Fin r → Set (Point d)) :=
  Packing f.X f.x B ∧ (∀ j, j ∈ P ∨ f.rank j < f.rank i → B j = f.A j) ∧
    ∀ u ∈ D, Free B u

open Classical in
def release :=
  (f.support i).filter fun u => ∃ B, f.Witness P D i B ∧ Free B u

def Unblocked := ∃ A ⊆ f.pool \ D, Row.Input f.x (f.support i) A

theorem pool_free {u} (hu : u ∈ f.pool) : Free f.A u :=
  fun j hj => (f.unused (by simpa [pool] using hu)).2 (Set.mem_iUnion.mpr ⟨j,hj⟩)

open Classical in
theorem release_sub : f.release P D i ⊆ f.support i := filter_subset _ _

theorem witness_floor {B} (h : f.Witness P D i B) : f.rank i ≤ rowRank (B i) := by
  let J := univ.filter fun j => f.rank i ≤ f.rank j
  have hs (j) (hj : j ∈ J) : (f.A j).ncard ≤ (f.A i).ncard := by
    have he (l) : (f.A l).ncard + f.rank l = d+1 := by
      simpa [rank,support,← Set.ncard_eq_toFinset_card] using (f.row l).size
    have := (mem_filter.mp hj).2
    have := he i
    have := he j
    omega
  have hh := replacement_bound (f.best _ h.1) J _ (by
    intro j hj
    exact (h.2.1 j (Or.inr (by simpa [J] using hj))).symm) hs i (by simp [J])
  exact Nat.sub_le_sub_left hh _

def Available (A : Finset (Point d)) :=
  ∃ B, f.Witness P D i B ∧ B i = f.A i ∧ ∀ u ∈ A, Free B u ∧ u ∉ D

theorem original_available (hd : D ⊆ f.pool) : f.Available P D i (f.pool \ D) :=
  ⟨f.A,⟨f.pack,fun _ _ => rfl,fun _ h => f.pool_free (hd h)⟩,rfl,
    fun _ h => ⟨f.pool_free (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩⟩

theorem release_change (hi : i ∉ P) {A} (ha : f.Available P D i A)
    {B : Finset (Point d)} (hb : B ⊆ A) (E : (f.row i).Change B) :
    E.drop ⊆ f.release P D i ∧ f.rank i ≤ rowRank (E.endpoint : Set (Point d)) := by
  classical
  obtain ⟨W,hw,hwi,hfree⟩ := ha
  let W' := Function.update W i (E.endpoint : Set (Point d))
  have he (y) (hy : y ∈ E.endpoint) : y ∈ W i ∨ y ∈ B := by
    have : y ∈ f.support i ∪ B := E.union ▸ mem_union_right (f.support i) hy
    rw [hwi,← coe_support]
    exact mem_union.mp this
  have hs : Packing f.X f.x W' := by
    apply hw.1.update i (coe_subset.mpr E.subset) E.valid
    intro j hj
    apply Set.disjoint_left.mpr
    intro y hy hyj
    rcases he y hy with h|h
    · exact Set.disjoint_left.mp (hw.1.disj hj) h hyj
    exact (hfree y (hb h)).1 j hyj
  have hw' : f.Witness P D i W' := by
    refine ⟨hs,fun j hj => ?_,fun y hy j => ?_⟩
    · have hne : j ≠ i := by rintro rfl; simp [hi] at hj
      simpa [W',hne] using hw.2.1 j hj
    by_cases hji : j = i
    · subst j
      rw [show W' i = _ from Function.update_self ..]
      intro h
      exact (he y h).elim (hw.2.2 y hy i) (fun h => (hfree y (hb h)).2 hy)
    simpa [W',hji] using hw.2.2 y hy j
  refine ⟨fun y hy => mem_filter.mpr ⟨E.inside hy,W',hw',?_⟩,
    by simpa [W'] using f.witness_floor P D i hw'⟩
  intro j
  by_cases hji : j = i
  · subst j
    rw [← E.diff] at hy
    simpa [W'] using (mem_sdiff.mp hy).2
  have hmem : y ∈ W i := by rw [hwi,← coe_support]; exact E.inside hy
  simpa [W',hji] using Set.disjoint_left.mp (hw.1.disj (Ne.symm hji)) hmem

theorem available_pool : f.pool ⊆ f.X \ f.support i := by
  intro u hu
  have hx := f.unused (show u ∈ f.U by simpa [pool] using hu)
  exact mem_sdiff.mpr ⟨hx.1,fun h => f.pool_free hu i (by rw [← coe_support]; exact h)⟩

theorem path_common (hi : i ∉ P) (hd : D ⊆ f.pool) (hu : f.Unblocked D i) :
    let s := f.rank i
    let m := transverse f.X f.x
    let t := (f.release P D i).card
    s*(s+1)*((f.pool \ D).card-s) ≤ min (t*(t-1)) ((m-s)*(m-s+1)) := by
  obtain ⟨A,ha,hc⟩ := hu
  have hp := (sdiff_subset (s := f.pool) (t := D)).trans (f.available_pool i)
  obtain ⟨E⟩ := (f.row i).change_exists (ha.trans hp) hc
  simpa only [coe_support,rank] using E.common ha hp (f.release_sub P D i) (f.rank i)
    (fun _ hb => f.release_change P D i hi (f.original_available P D i hd) hb)

theorem support_separate {j} (h : i ≠ j) : Disjoint (f.support i) (f.support j) :=
  disjoint_left.mpr fun y hi hj => Set.disjoint_left.mp (f.pack.disj h)
    (by rw [← coe_support];exact hi : y ∈ f.A i) (by rw [← coe_support];exact hj)

theorem path_step (hi : i ∉ P) (hd : D ⊆ f.pool)
    {A : Finset (Point d)} (ha : A ⊆ f.pool \ D) (hc : Row.Input f.x (f.support i) A)
    (J : Finset (Fin r)) (hj : ∀ j ∈ J, i ≠ j ∧ f.rank i ≤ f.rank j) :
    let s := f.rank i
    let m := transverse f.X f.x
    let t := (f.release P D i).card
    s*((f.pool \ D).card + ∑ j ∈ J, (f.release (insert i P) (D ∪ A) j).card) ≤
      min (t*(t-1)) ((m-s)*(m-s+1)) := by
  classical
  let Y := f.release (insert i P) (D ∪ A)
  let L := (f.pool \ D) ∪ J.biUnion Y
  have hY (j) : Y j ⊆ f.support j := f.release_sub _ _ _
  have hsep : (J : Set (Fin r)).PairwiseDisjoint Y :=
    fun j _ l _ h => (f.support_separate j h).mono (hY j) (hY l)
  have hdis : Disjoint (f.pool \ D) (J.biUnion Y) := by
    apply disjoint_left.mpr
    intro u hu h
    obtain ⟨j,_,hy⟩ := mem_biUnion.mp h
    apply f.pool_free (mem_sdiff.mp hu).1 j
    rw [← coe_support]; exact hY j hy
  have he : L.card = (f.pool \ D).card + ∑ j ∈ J, (Y j).card := by
    rw [card_union_of_disjoint hdis,card_biUnion hsep]
  have hl : L ⊆ f.X \ f.support i := by
    apply union_subset (sdiff_subset.trans (f.available_pool i))
    intro u hu
    obtain ⟨j,hj',hy⟩ := mem_biUnion.mp hu
    exact mem_sdiff.mpr ⟨(f.row j).sub (hY j hy),
      disjoint_right.mp (f.support_separate i (hj j hj').1) (hY j hy)⟩
  have hav (y) (hy : y ∈ L) : f.Available P D i (insert y A) := by
    rcases mem_union.mp hy with h|h
    · obtain ⟨W,hw,hwi,hf⟩ := f.original_available P D i hd
      exact ⟨W,hw,hwi,fun u hu => hf u (insert_subset h ha hu)⟩
    obtain ⟨j,hj',hy⟩ := mem_biUnion.mp h
    obtain ⟨hy,W,hw,hf⟩ := mem_filter.mp hy
    refine ⟨W,⟨hw.1,fun l h => hw.2.1 l ?_,fun u hu => hw.2.2 u (mem_union_left _ hu)⟩,
      hw.2.1 i (Or.inl (mem_insert_self ..)),?_⟩
    · exact h.imp (fun hl => mem_insert_of_mem hl) (fun hl => hl.trans_le (hj j hj').2)
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hf,fun h => f.pool_free (hd h) j (by rw [← coe_support]; exact hy)⟩
    exact ⟨hw.2.2 u (mem_union_right _ hu),(mem_sdiff.mp (ha hu)).2⟩
  have hh := (f.row i).group_bound (ha.trans subset_union_left) hl hc (f.release_sub P D i)
    (by
      intro y hy B hb hB
      obtain ⟨E⟩ := (f.row i).change_exists
        (hb.trans (insert_subset (hl hy) (ha.trans (sdiff_subset.trans (f.available_pool i))))) hB
      exact ⟨E,by simpa only [coe_support,rank] using f.release_change P D i hi (hav y hy) hb E⟩)
  dsimp only at hh
  rw [he] at hh
  simpa only [coe_support,rank,Y] using hh

end
end Cascade.Failure
