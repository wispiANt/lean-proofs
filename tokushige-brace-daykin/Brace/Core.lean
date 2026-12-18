module

public import Brace.Split

@[expose] public section

/-! Tight pair. Shift the intersection to an initial segment, then work
with whole-cube cylinders for the sections in the tight-pair argument. -/
open Finset EF
namespace Brace
variable {r n : ℕ} {A : Family n} {C : PointSet n} {i j : Fin n}

def Initial (C : PointSet n) := ∀ i ∈ C, ∀ j : Fin n, j ∉ C → i < j

theorem tight_core (hs : Leftward A) (ex : ∃ X ∈ A, ∃ Y ∈ A, (X ∩ Y).card = r-1) :
    ∃ C : PointSet n, C.card = r-1 ∧ Initial C ∧ ∃ X ∈ A, ∃ Y ∈ A, X ∩ Y = C := by
  classical
  let T : Family n := univ.filter fun D =>
    D.card = r-1 ∧ ∃ X ∈ A, ∃ Y ∈ A, X ∩ Y = D
  obtain ⟨X,hX,Y,hY,e⟩ := ex
  have ne : T.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,e,X,hX,Y,hY,rfl⟩⟩
  obtain ⟨D,hD,minimal⟩ := exists_min_image T labelSum ne
  obtain ⟨hc,hpair⟩ := (mem_filter.mp hD).2
  refine ⟨D,hc,?_,hpair⟩
  rintro a ha b hb
  by_contra! bad
  have hba : b < a := lt_of_le_of_ne bad (by rintro rfl; contradiction)
  obtain ⟨P,hP,Q,hQ,eq⟩ := hpair
  let shiftOne (Z : PointSet n) := if b ∈ Z then Z else insert b (Z.erase a)
  have good (Z) (hz : Z ∈ A) (haz : a ∈ Z) : shiftOne Z ∈ A := by
    unfold shiftOne
    split
    · exact hz
    · exact hs _ hz b a hba (by assumption) haz
  have ha' := mem_inter.mp (show a ∈ P ∩ Q by rwa [eq])
  have eq' : shiftOne P ∩ shiftOne Q = insert b (D.erase a) := by
    ext x
    have hx := Finset.ext_iff.mp eq x
    have hb' : b ∉ P ∩ Q := by rwa [eq]
    simp only [shiftOne,mem_inter] at hx hb' ⊢
    split_ifs <;> simp only [mem_insert,mem_erase] <;> grind
  have fresh : b ∉ D.erase a := fun h => hb (mem_erase.mp h).2
  have le := minimal (insert b (D.erase a)) (mem_filter.mpr ⟨mem_univ _,by
    rw [card_insert_of_notMem fresh,card_erase_add_one ha,hc],
    _,good _ hP ha'.1,_,good _ hQ ha'.2,eq'⟩)
  unfold labelSum at le
  rw [sum_insert fresh,← add_sum_erase D _ ha] at le
  exact (not_le_of_gt (Nat.add_lt_add_right hba _)) le

theorem tight_rows (hr : 3 ≤ r) (hn : 0 < n) (h : Feasible r A) (hc : C.card = r-1)
    (ex : ∃ X ∈ A, ∃ Y ∈ A, X ∩ Y = C) (Z) (hz : Z ∈ A) : (C \ Z).card ≤ 1 := by
  obtain ⟨X,hx,Y,hy,he⟩ := ex
  let f : Fin 3 → PointSet n := fun k => if k = 0 then X else if k = 1 then Y else Z
  have hf (k) : f k ∈ A := by unfold f; split_ifs <;> assumption
  have bound : r-3+1 ≤ (Z ∩ C).card := by
    apply (fewer hn h hr f hf).trans
    apply card_le_card
    intro a ha
    have m := (mem_filter.mp ha).2
    rw [← he]
    exact mem_inter.mpr ⟨by simpa [f] using m 2,mem_inter.mpr
      ⟨by simpa [f] using m 0,by simpa [f] using m 1⟩⟩
  rw [card_sdiff]
  omega

theorem cyl_up (hu : Up A) (C U : PointSet n) : Up (cyl A C U) := by
  intro X hx Y hy
  exact mem_cyl.mpr (hu _ (mem_cyl.mp hx) _ (union_subset_union (Subset.refl _) (sdiff_subset_sdiff hy (Subset.refl _))))

theorem meet (hr : 3 ≤ r) (hn : 0 < n) (h : Feasible r A)
    (hc : C.card = r-1) (hi : i ∈ C)
    {X Y : PointSet n} (hx : X ∈ cyl A C C) (hy : Y ∈ cyl A C (C.erase i)) :
    ((X ∩ Y) \ C).Nonempty := by
  by_contra he
  have sub : (C ∪ (X \ C)) ∩ (C.erase i ∪ (Y \ C)) ⊆ C.erase i := by
    intro a ha
    have : a ∉ (X ∩ Y) \ C := fun ha' => he ⟨a,ha'⟩
    simp only [mem_inter,mem_sdiff,mem_erase,mem_union] at ha this ⊢
    grind
  have le := (pair (by omega : 2 ≤ r) hn h _ (mem_cyl.mp hx) _ (mem_cyl.mp hy)).trans
    (card_le_card sub)
  rw [card_erase_of_mem hi] at le
  omega

theorem fill (hs : Leftward A) (init : Initial C) (hi : i ∈ C)
    {X : PointSet n} (hx : X ∈ cyl A C (C.erase i)) (z : Fin n) (hz : z ∈ X \ C) :
    X.erase z ∈ cyl A C C := by
  obtain ⟨hX,hzC⟩ := mem_sdiff.mp hz
  have moved := hs _ (mem_cyl.mp hx) i z (init i hi z hzC) (by simp [hi]) (by simp [hX,hzC])
  apply mem_cyl.mpr
  convert moved using 1
  ext a
  simp only [mem_erase,mem_union,mem_sdiff,mem_insert]
  grind

theorem hole_pair (hr : 3 ≤ r) (hn : 0 < n) (h : Feasible r A)
    (hu : Up A) (hs : Leftward A) (hc : C.card = r-1) (init : Initial C) (hi : i ∈ C)
    (X) (hx : X ∈ cyl A C (C.erase i)) (Y) (hy : Y ∈ cyl A C (C.erase i)) :
    2 ≤ (X ∩ Y).card := by
  have hd : X ∈ cyl A C C := mem_cyl.mpr (hu _ (mem_cyl.mp hx) _
    (union_subset_union (erase_subset ..) (Subset.refl _)))
  obtain ⟨z,hz⟩ := meet hr hn h hc hi hd hy
  obtain ⟨⟨zx,zy⟩,zc⟩ := by simpa only [mem_sdiff,mem_inter] using hz
  obtain ⟨w,hw⟩ := meet hr hn h hc hi (fill hs init hi hx z (mem_sdiff.mpr ⟨zx,zc⟩)) hy
  obtain ⟨⟨⟨wz,wx⟩,wy⟩,_⟩ := by simpa only [mem_sdiff,mem_inter,mem_erase] using hw
  exact one_lt_card.mpr ⟨w,mem_inter.mpr ⟨wx,wy⟩,z,mem_inter.mpr ⟨zx,zy⟩,wz⟩

theorem nested (hs : Leftward A) (hi : i ∈ C) (hj : j ∈ C) (hij : i < j) :
    cyl A C (C.erase i) ⊆ cyl A C (C.erase j) := by
  intro X hx
  have moved := hs _ (mem_cyl.mp hx) i j hij (by simp [hi]) (by simp [hj,hij.ne'])
  apply mem_cyl.mpr
  convert moved using 1
  ext a
  simp only [mem_erase,mem_union,mem_sdiff,mem_insert]
  grind

theorem hole_triple (hr : 3 ≤ r) (hn : 0 < n) (h : Feasible r A)
    (hs : Leftward A) (hc : C.card = r-1) (init : Initial C)
    (hi : i ∈ C) (hj : j ∈ C) (hij : i < j) :
    Cross 2 (fun _ : Fin 3 => cyl A C (C.erase i)) := by
  intro X hx
  let T := (univ : PointSet n).filter fun a => ∀ k, a ∈ X k
  change 2 ≤ T.card
  by_contra! small
  have ht : T.card ≤ 1 := by omega
  have ex : ∃ W ∈ A, (∀ a ∈ W, a ∉ C → a ∈ X 2) ∧ ∀ a ∈ T, a ∉ C → a ∉ W := by
    by_cases et : ∃ z ∈ T, z ∉ C
    · obtain ⟨z,hz,hzc⟩ := et
      have hz' := (mem_filter.mp hz).2 (2 : Fin 3)
      refine ⟨_,mem_cyl.mp (fill hs init hi (hx 2) z (mem_sdiff.mpr ⟨hz',hzc⟩)),?_,?_⟩
      · intro a ha hac
        exact (mem_erase.mp (mem_sdiff.mp ((mem_union.mp ha).resolve_left hac)).1).2
      intro a ha _
      rw [card_le_one.mp ht a ha z hz]
      simp [hzc]
    · exact ⟨_,mem_cyl.mp (hx 2),fun a ha hac => (mem_sdiff.mp ((mem_union.mp ha).resolve_left (fun h => hac (mem_erase.mp h).2))).1,fun a ha hac => (et ⟨a,ha,hac⟩).elim⟩
  obtain ⟨W,hw,tail,avoid⟩ := ex
  let P := C.erase j ∪ (X 0 \ C)
  let Q := C.erase i ∪ (X 1 \ C)
  have hP : P ∈ A := mem_cyl.mp (nested hs hi hj hij (hx 0))
  have hQ : Q ∈ A := mem_cyl.mp (hx 1)
  let f : Fin 3 → PointSet n := fun k => if k = 0 then P else if k = 1 then Q else W
  have hf (k) : f k ∈ A := by unfold f; split_ifs <;> assumption
  have bound : r-3+1 ≤ ((C.erase i).erase j).card := by
    apply (fewer hn h hr f hf).trans
    apply card_le_card
    intro a ha
    have m := (mem_filter.mp ha).2
    have aP : a ∈ P := by simpa [f] using m 0
    have aQ : a ∈ Q := by simpa [f] using m 1
    have aW : a ∈ W := by simpa [f] using m 2
    simp only [P,Q,mem_union,mem_sdiff,mem_erase] at aP aQ ⊢
    by_cases ac : a ∈ C
    · grind
    exfalso
    -- A member filling the third hole can only delete a tail label.
    have h2 : a ∈ X 2 := tail a aW ac
    apply avoid a _ ac aW
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro k
    have kcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases kcases with rfl|rfl|rfl <;> grind
  rw [card_erase_of_mem (mem_erase.mpr ⟨hij.ne',hj⟩),card_erase_of_mem hi] at bound
  omega
end Brace
