module

public import FK.Bound
public import EMC.Induction

@[expose] public section

open Finset UniformEMC
namespace FK

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

private def Ready (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ X ∈ F, X.card = k) ∧ EMC.NoThree F ∧
  (∀ X ∈ F, 1 ≤ (X ∩ block n 3).card) ∧
  ∀ a ∈ block n 3, ∃ X ∈ F, X ∩ block n 3 = {a}

private theorem relabel (hn : 3 ≤ n) (hu : ∀ X ∈ F, X.card = k) (ht : EMC.NoThree F)
    (esc : ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ F, Disjoint X T) (C : Finset (Fin n))
    (hc : C.card ≤ 3) (cov : ∀ X ∈ F, ¬ Disjoint X C) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ Ready (n := n) k G := by
  have eq : C.card = 3 := by
    by_contra ne
    obtain ⟨X,hx,d⟩ := esc C (by omega)
    exact cov X hx d
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq C (block n 3) (eq.trans (card_block hn).symm)
  let f := e.toEmbedding
  let G := F.image (Finset.map f)
  change C.map f = _ at he
  refine ⟨G,card_image_of_injective _ (map_injective f),?_,?_,?_,?_⟩
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    rw [card_map,hu _ hy]
  · rintro ⟨X,hx,Y,hy,Z,hz,d,b,c⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
    exact ht ⟨A,ha,B,hb,D,hd,(disjoint_map f).mp d,(disjoint_map f).mp b,
      (disjoint_map f).mp c⟩
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    rw [← he, ← map_inter, card_map]
    exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (cov Y hy))
  · rw [← he]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    obtain ⟨X,hx,d⟩ := esc (C.erase b) (by rw [card_erase_of_mem hb,eq])
    have es : X ∩ C = {b} := by
      obtain ⟨c,cx,cc⟩ := not_disjoint_iff.mp (cov X hx)
      have only : ∀ y ∈ X, y ∈ C → y = b := by
        intro y hy hc'
        by_contra ne
        exact disjoint_left.mp d hy (mem_erase.mpr ⟨ne,hc'⟩)
      obtain rfl := only c cx cc
      ext y
      simp only [mem_inter,mem_singleton]
      exact ⟨fun q => only y q.1 q.2,by rintro rfl; exact ⟨cx,cc⟩⟩
    exact ⟨X.map f,mem_image_of_mem _ hx,by rw [← map_inter,es,map_singleton]⟩

private theorem same_trace {i j : Fin n} (hi : 3 ≤ i.val) (hij : i < j)
    (X : Finset (Fin n)) :
    shiftSet i j X ∩ block n 3 = X ∩ block n 3 := by
  ext a
  by_cases ha : a ∈ block n 3
  · have val : a.val < 3 := (mem_filter.mp ha).2
    have ai : a ≠ i := by omega
    have aj : a ≠ j := by omega
    unfold shiftSet
    split <;> simp [ai,aj]
  · simp [ha]

private theorem shift_in {i j : Fin n} {X : Finset (Fin n)} (hx : X ∈ F) :
    shiftSet i j X ∈ shift i j F := by
  by_cases he : shiftSet i j X ∈ F
  · apply mem_shift.mpr
    left
    refine ⟨he,?_⟩
    suffices shiftSet i j (shiftSet i j X) = shiftSet i j X by rwa [this]
    unfold shiftSet
    split <;> simp_all
  · exact mem_shift.mpr (Or.inr ⟨X,hx,he,rfl⟩)

private theorem prepare (hk : 2 ≤ k) (h : Ready k F) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ Ready k G ∧
      ∀ i j : Fin n, 3 ≤ i.val → i < j → shift i j G = G := by
  induction hw : weight F using Nat.strong_induction_on generalizing F with
  | _ w ih =>
    subst hw
    by_cases hall : ∀ i j : Fin n, 3 ≤ i.val → i < j → shift i j F = F
    · exact ⟨F,rfl,h,hall⟩
    push Not at hall
    obtain ⟨i,j,hi,hij,ne⟩ := hall
    have hu := sized_shift (i := i) (j := j) h.1
    have r : Ready k (shift i j F) := by
      refine ⟨hu,EMC.noThree_of_uniform (by omega) hu
        ((EMC.noThreeDistinct h.2.1).shift i j),?_,?_⟩
      · intro X hx
        rcases mem_shift.mp hx with ⟨hy,_⟩|⟨Y,hy,_,rfl⟩
        · exact h.2.2.1 X hy
        · rw [same_trace hi hij]
          exact h.2.2.1 Y hy
      · intro a ha
        obtain ⟨X,hx,eq⟩ := h.2.2.2 a ha
        exact ⟨_,shift_in (i := i) (j := j) hx,(same_trace hi hij X).trans eq⟩
    obtain ⟨G,eq,hg⟩ := ih _ (weight_shift_lt hij ne) r rfl
    exact ⟨G,eq.trans (card_shift _ _ _),hg⟩

private theorem prefix_subset {a b : ℕ} (h : a ≤ b) : block n a ⊆ block n b := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

private theorem singleton_present (hk : 2 ≤ k) (hn : 3*k ≤ n) (h : Ready k F)
    (stable : ∀ i j : Fin n, 3 ≤ i.val → i < j → shift i j F = F)
    {X : Finset (Fin n)} (hx : X ∈ (block n (k+2)).powersetCard k)
    (small : (X ∩ block n 3).card ≤ 1) : X ∈ F := by
  obtain ⟨sub,cx⟩ := mem_powersetCard.mp hx
  have s : X ∪ block n 3 ⊆ block n (k+2) := union_subset sub (prefix_subset (by omega))
  have count := card_union_add_card_inter X (block n 3)
  rw [cx,card_block (by omega : 3 ≤ n)] at count
  have size : (block n (k+2)).card = k+2 := card_block (by omega)
  have eq := eq_of_subset_of_card_le s (by omega)
  have upper := card_le_card s
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (X ∩ block n 3).card = 1 by omega)
  have am : a ∈ block n 3 := (mem_inter.mp (show a ∈ X ∩ block n 3 by simp [ha])).2
  let U := F.filter fun Y => Y ∩ block n 3 = {a}
  obtain ⟨Z,hz,cz⟩ := h.2.2.2 a am
  obtain ⟨Y,hy,minY⟩ := exists_min_image U (fun W => ∑ w ∈ W, w.val)
    ⟨Z,mem_filter.mpr ⟨hz,cz⟩⟩
  obtain ⟨yf,yt⟩ := mem_filter.mp hy
  have cy := h.1 Y yf
  by_contra miss
  have ne : X ≠ Y := by rintro rfl; contradiction
  obtain ⟨i,ix,iy⟩ := not_subset.mp (show ¬ X ⊆ Y from
    fun s' => ne (eq_of_subset_of_card_le s' (by omega)))
  obtain ⟨j,jy,jx⟩ := not_subset.mp (show ¬ Y ⊆ X from
    fun s' => ne (eq_of_subset_of_card_le s' (by omega)).symm)
  have hi : 3 ≤ i.val := by
    by_contra! lt
    have mi : i ∈ X ∩ block n 3 := mem_inter.mpr ⟨ix,mem_filter.mpr ⟨mem_univ _,lt⟩⟩
    rw [ha,← yt] at mi
    exact iy (mem_inter.mp mi).1
  have hj : k+2 ≤ j.val := by
    by_contra! lt
    have mj : j ∈ block n (k+2) := mem_filter.mpr ⟨mem_univ _,lt⟩
    rw [← eq] at mj
    have mt := mem_inter.mpr ⟨jy,(mem_union.mp mj).resolve_left jx⟩
    rw [yt,← ha] at mt
    exact jx (mem_inter.mp mt).1
  have il : i.val < k+2 := (mem_filter.mp (sub ix)).2
  have hij : i < j := by omega
  have new : shiftSet i j Y ∈ F := stable i j hi hij ▸ shift_in yf
  exact (sum_shiftSet_lt hij jy iy).not_ge (minY _ (mem_filter.mpr
    ⟨new,(same_trace hi hij Y).trans yt⟩))

private theorem complete_prefix (hk : 2 ≤ k) (hn : 3*k ≤ n) (h : Ready k F)
    (stable : ∀ i j : Fin n, 3 ≤ i.val → i < j → shift i j F = F) :
    EMC.NoThree (F ∪ (block n (k+2)).powersetCard k) := by
  let C := block n 3
  have info : ∀ X ∈ F ∪ (block n (k+2)).powersetCard k,
      1 ≤ (X ∩ C).card ∧ ((X ∩ C).card ≤ 1 → X ∈ F) := by
    intro X hx
    rcases mem_union.mp hx with old|new
    · exact ⟨h.2.2.1 X old,fun _ => old⟩
    have get := singleton_present hk hn h stable new
    exact ⟨by
      by_contra! lt
      exact lt.not_ge (h.2.2.1 X (get lt.le)),get⟩
  rintro ⟨X,hx,Y,hy,Z,hz,d,e,f⟩
  have ub : ((X ∩ C ∪ Y ∩ C) ∪ Z ∩ C).card ≤ C.card := card_le_card
    (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  have d' : Disjoint (X ∩ C) (Y ∩ C) := d.mono inter_subset_left inter_subset_left
  have e' : Disjoint (X ∩ C ∪ Y ∩ C) (Z ∩ C) :=
    disjoint_union_left.mpr ⟨e.mono inter_subset_left inter_subset_left,
      f.mono inter_subset_left inter_subset_left⟩
  rw [card_union_of_disjoint e',card_union_of_disjoint d',
    show C.card = 3 from card_block (by omega)] at ub
  obtain ⟨a,ax⟩ := info X hx
  obtain ⟨b,by'⟩ := info Y hy
  obtain ⟨c,cz⟩ := info Z hz
  exact h.2.1 ⟨X,ax (by omega),Y,by' (by omega),Z,cz (by omega),d,e,f⟩

private def Goal (n k b : ℕ) : Prop :=
  ∃ G : Finset (Finset (Fin n)), b ≤ G.card ∧ Shifted G ∧ (∀ X ∈ G, X.card = k) ∧
    EMC.NoThree G ∧ ∃ X ∈ G, Disjoint X (block n 2)

private theorem shift_prefix (hk : 2 ≤ k) (hn : 3*k ≤ n) (hu : ∀ X ∈ F, X.card = k)
    (ht : EMC.NoThree F) (sub : (block n (k+2)).powersetCard k ⊆ F) {b : ℕ}
    (big : b ≤ F.card) : Goal n k b := by
  revert hu ht sub big
  refine shift_induction (P := fun A => (∀ X ∈ A, X.card = k) → EMC.NoThree A →
    (block n (k+2)).powersetCard k ⊆ A → b ≤ A.card → Goal n k b) ?_ ?_ F
  · intro A hs hu ht sub big
    refine ⟨A,big,hs,hu,ht,block n (k+2) \ block n 2,sub (mem_powersetCard.mpr
      ⟨sdiff_subset,?_⟩),sdiff_disjoint⟩
    rw [card_sdiff_of_subset (prefix_subset (by omega)),card_block (by omega),
      card_block (by omega)]
    omega
  · intro A i j hij ih hu ht sub big
    have u := sized_shift (i := i) (j := j) hu
    refine ih u (EMC.noThree_of_uniform (by omega) u
      ((EMC.noThreeDistinct ht).shift i j)) ?_ (by rwa [card_shift])
    intro X hx
    obtain ⟨s,c⟩ := mem_powersetCard.mp hx
    refine mem_shift.mpr (Or.inl ⟨sub hx,sub (mem_powersetCard.mpr
      ⟨?_,(card_shiftSet i j X).trans c⟩)⟩)
    unfold shiftSet
    split
    · next h =>
        have lt : j.val < k+2 := (mem_filter.mp (s h.1)).2
        exact insert_subset (mem_filter.mpr ⟨mem_univ _,by omega⟩) ((erase_subset _ _).trans s)
    · exact s

/-- Shift until a two-point cover appears. Just before that shift the family has
a three-point cover. Compressing outside those marks and filling in the first
k+2 points provides a witness that survives all further shifts. -/
theorem reassemble (hk : 2 ≤ k) (hn : 3*k ≤ n) (h : Admissible k F) :
    ∃ G : Finset (Finset (Fin n)), F.card ≤ G.card ∧ Shifted G ∧
      (∀ X ∈ G, X.card = k) ∧ EMC.NoThree G ∧ ∃ X ∈ G, Disjoint X (block n 2) := by
  suffices ∀ A : Finset (Finset (Fin n)), (∀ X ∈ A, X.card = k) → EMC.NoThree A →
      (∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ A, Disjoint X T) → Goal n k A.card from
    this F h.uniform h.noThree h.escape
  intro A
  refine shift_induction (P := fun B => (∀ X ∈ B, X.card = k) → EMC.NoThree B →
    (∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ B, Disjoint X T) → Goal n k B.card) ?_ ?_ A
  · intro B hs hu ht esc
    exact ⟨B,le_rfl,hs,hu,ht,esc (block n 2) (card_block (by omega)).le⟩
  intro B i j hij ih hu ht esc
  by_cases ok : ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ shift i j B, Disjoint X T
  · have u := sized_shift (i := i) (j := j) hu
    simpa only [card_shift] using ih u (EMC.noThree_of_uniform (by omega) u
      ((EMC.noThreeDistinct ht).shift i j)) ok
  push Not at ok
  obtain ⟨T,ct,cov⟩ := ok
  have old : ∀ X ∈ B, ¬ Disjoint X (insert j T) := by
    intro X hx d
    obtain ⟨hj,dt⟩ := disjoint_insert_right.mp d
    have fix : shiftSet i j X = X := by simp [shiftSet,hj]
    exact cov X (by simpa only [fix] using shift_in (i := i) (j := j) hx) dt
  obtain ⟨D,cd,hd⟩ := relabel (by omega) hu ht esc (insert j T)
    ((card_insert_le _ _).trans (by omega)) old
  obtain ⟨G,cg,hg,stable⟩ := prepare hk hd
  refine shift_prefix hk hn ?_ (complete_prefix hk hn hg stable)
    subset_union_right (by rw [← cd,← cg]; exact card_le_card subset_union_left)
  intro X hx
  exact (mem_union.mp hx).elim (hg.1 X) (fun m => (mem_powersetCard.mp m).2)

end FK
