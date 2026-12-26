module

public import FranklWangUniform.LocalEquality
public import FranklWangUniform.Tightness

@[expose] public section

namespace FranklWangUniform
open Finset

theorem peel_block {n r b : ℕ} {U x : Finset (Fin n)}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hu : U.card = (b+1)*r) (hx : (U ∩ x).card ≤ b+1) :
    ∃ Y ⊆ U, Y.card = r ∧ (Y ∩ x).card ≤ 1 ∧ ((U \ Y) ∩ x).card ≤ b := by
  have h : b+r ≤ b*r+1 := by nlinarith
  have le : b+1 ≤ b*r+1 := by nlinarith
  by_cases e : (U ∩ x).Nonempty
  · obtain ⟨w,hw⟩ := e
    obtain ⟨hw,hxw⟩ := mem_inter.mp hw
    obtain ⟨A,sa,ca⟩ := exists_subset_card_eq (show r-1 ≤ (U \ x).card by
      rw [card_sdiff,inter_comm,hu]; rw [add_mul,one_mul]; omega)
    have hn : w ∉ A := fun h => (mem_sdiff.mp (sa h)).2 hxw
    refine ⟨insert w A,insert_subset hw (sa.trans sdiff_subset),by
      rw [card_insert_of_notMem hn,ca]; omega,?_,?_⟩
    · apply (card_le_card (show insert w A ∩ x ⊆ {w} from ?_)).trans (card_singleton _).le
      intro z hz
      obtain ⟨hz,hzx⟩ := mem_inter.mp hz
      exact mem_singleton.mpr ((mem_insert.mp hz).resolve_right fun h => (mem_sdiff.mp (sa h)).2 hzx)
    have s : (U \ insert w A) ∩ x ⊆ (U ∩ x).erase w := by
      intro z hz; simp at hz ⊢; tauto
    exact (card_le_card s).trans (by rw [card_erase_of_mem (mem_inter.mpr ⟨hw,hxw⟩)]; omega)
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq (show r ≤ U.card by rw [hu,add_mul,one_mul]; omega)
  have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e)
  exact ⟨Y,sy,cy,(card_le_card (inter_subset_inter sy Subset.rfl)).trans (by omega),
    (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans (by omega)⟩

namespace TailData
variable {p : EndpointParameters} (T : TailData p) {x Y : Finset (Fin p.n)} {w : Fin p.n}

theorem star_forbidden (hx : x ∈ T.single) (hg : p.d-p.l = 1)
    (hw : w ∈ T.tail \ x)
    (hstar : ∀ A ∈ (T.tail \ x).powersetCard p.d, w ∉ A → A ∈ T.legal)
    (sy : Y ⊆ T.tail.erase w) (cy : Y.card = p.d-1) (hy : (Y ∩ x).card ≤ 1) :
    insert w Y ∉ T.legal := by
  intro h
  let Q := T.tail \ x
  have hq : Q.card = p.q := T.active_card hx
  have hq' : p.q = p.d+p.l := rfl
  have hd := p.two_le_d
  have hn : w ∉ Y := fun e => notMem_erase _ _ (sy e)
  have e : Q ∩ insert w Y = insert w (Y \ x) := by
    ext j
    have sj : j ∈ Y → j ∈ T.tail := fun h => mem_of_mem_erase (sy h)
    simp only [Q,mem_inter,mem_insert,mem_sdiff] at hw ⊢
    grind
  have hle : (Q \ insert w Y).card ≤ p.d := by
    rw [card_sdiff,inter_comm,e,card_insert_of_notMem (fun h => hn (mem_sdiff.mp h).1),
      card_sdiff (t := Y),inter_comm x Y]
    omega
  obtain ⟨B,hb,sb,cb⟩ := exists_subsuperset_card_eq
    (show Q \ insert w Y ⊆ Q.erase w by intro j hj; simp at hj ⊢; tauto)
    hle (by rw [card_erase_of_mem (show w ∈ Q from hw),hq]; omega)
  have hB := hstar B (mem_powersetCard.mpr ⟨sb.trans (erase_subset _ _),cb⟩)
    (fun e => notMem_erase _ _ (sb e))
  apply T.active_no_cover hx h hB
  intro j hj
  by_cases e : j ∈ insert w Y
  · exact mem_union_left _ e
  exact mem_union_right _ (hb (mem_sdiff.mpr ⟨hj,e⟩))

theorem exclude_star (hx : x ∈ T.single) (hp : T.BasePartition) (hg : p.d-p.l = 1)
    (hw : w ∈ T.tail \ x)
    (hstar : ∀ A ∈ (T.tail \ x).powersetCard p.d, w ∉ A → A ∈ T.legal) : False := by
  have hd := p.two_le_d
  have hl := p.l_lt_d
  have h4 : p.d ≤ 4 := by
    by_cases h : p.d ≤ 5
    · have := p.small h; omega
    have := p.large (by omega); omega
  have ht := (mem_sdiff.mp hw).1
  let U := T.tail.erase w
  have hu : U.card = (2+1)*(p.d-1) := by
    unfold U
    rw [card_erase_of_mem ht,T.tail_card,EndpointParameters.n,EndpointParameters.q]
    omega
  have cx := (mem_powersetCard.mp (mem_filter.mp hx).1).2
  have h := card_le_card (inter_subset_right (s₁ := U) (s₂ := x))
  obtain ⟨Y,sy,cy,ey,ry⟩ := peel_block (x := x) (by omega) (by decide) hu (by omega)
  obtain ⟨Z,sz,cz,ez,rz⟩ := peel_block (x := x) (r := p.d-1) (b := 1) (U := U \ Y)
    (by omega) (by decide) (by rw [card_sdiff_of_subset sy]; omega) ry
  let B := (U \ Y) \ Z
  have cb : B.card = p.d-1 := by
    unfold B
    rw [card_sdiff_of_subset sz,card_sdiff_of_subset sy]; omega
  have hr : insert w Y ∈ T.forbidden (p.l+1) := mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset ht (sy.trans (erase_subset _ _)),by
      rw [card_insert_of_notMem (fun h => notMem_erase _ _ (sy h))]; omega⟩,
    T.star_forbidden hx hg hw hstar sy cy ey⟩
  have hn (A) (sa : A ⊆ U) (ca : A.card = p.d-1) (ha : (A ∩ x).card ≤ 1) : A ∉ T.single :=
    fun h => T.star_forbidden hx hg hw hstar sa ca ha
      (T.single_extension_legal h (mem_sdiff.mpr ⟨ht,fun e => notMem_erase _ _ (sa e)⟩))
  have eq : Z ∪ B = T.tail \ insert w Y := by
    unfold B
    rw [union_sdiff_of_subset sz]
    ext; simp [U]; tauto
  exact (hp _ hr Z B cz cb (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h) eq).elim
    (hn Z (sz.trans sdiff_subset) cz ez) (hn B (sdiff_subset.trans sdiff_subset) cb rz)

end TailData
end FranklWangUniform
