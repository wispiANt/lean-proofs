module

public import FranklWangUniform.LocalSmall
public import FranklWangUniform.TriangleValue

@[expose] public section

namespace FranklWangUniform.Local
open Finset DrawSpace
noncomputable section
variable {n i : ℕ} {Q Y A : Finset (Fin n)} {F : Family n}

def level (F : Family n) (i : ℕ) := F.filter (fun S => S.card = i)
def num (F : Family n) (i : ℕ) := (level F i).card

theorem level_mem : A ∈ level F i ↔ A ∈ F ∧ A.card = i := mem_filter

theorem level_sub (hf : F ⊆ Q.powerset) (i : ℕ) : level F i ⊆ Q.powersetCard i :=
  fun _ ha => mem_powersetCard.mpr ⟨mem_powerset.mp (hf (level_mem.mp ha).1),(level_mem.mp ha).2⟩

theorem robust_sub (F : Family n) : robust F ⊆ F := filter_subset _ _

theorem level_clique (hf : F ⊆ Q.powerset) (hy : Y ∈ level (robust F) (i+1)) :
    Y ∈ cliqueLayer Q i F :=
  mem_filter.mpr ⟨level_sub ((robust_sub _).trans hf) _ hy,(robust_mem.mp (level_mem.mp hy).1).2⟩

theorem all_edges (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F)
    (hy : Y ∈ level (robust F) (i+1)) : level F 2 ⊆ Y.powersetCard 2 := by
  intro A ha
  obtain ⟨ha,hc⟩ := level_mem.mp ha
  have h := clique_hits hi (level_clique hf hy) ha
  exact mem_powersetCard.mpr ⟨inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right
    (by omega)),hc⟩

theorem graph_bound (hs : level F 2 ⊆ Q.powersetCard 2)
    (hi : PairwiseIntersecting 1 F) (hq : 4 ≤ Q.card) :
    num F 2 ≤ Q.card-1 := by
  simpa [num] using ekr_on hs (fun _ ha _ hb =>
    hi _ (level_mem.mp ha).1 _ (level_mem.mp hb).1) hq

theorem triangle_count (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F) :
    num (robust F) 3 ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  have e := two_cliques hi (level_clique hf hb) (level_clique hf ha)
  have h₁ := (level_mem.mp ha).2
  have h₂ := (level_mem.mp hb).2
  exact (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem full_triangle (hy : Y.card = 3) (hs : level F 2 ⊆ Y.powersetCard 2)
    (he : 3 ≤ num F 2) (hm : IncreasingOn Q F) (hY : Y ⊆ Q) :
    Y ∈ level (robust F) 3 := by
  have eq := eq_of_subset_of_card_le hs (by rw [card_powersetCard,hy]; exact he)
  have h (x) (hx : x ∈ Y) : Y.erase x ∈ F := by
    have : Y.erase x ∈ level F 2 := by
      rw [eq]
      exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hx,hy]⟩
    exact (level_mem.mp this).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
  exact level_mem.mpr ⟨robust_mem.mpr ⟨hm _ (h x hx) _ hY (erase_subset _ _),h⟩,hy⟩

def vertices (F : Family n) := (level F 2).biUnion id

theorem vertices_sub (hs : level F 2 ⊆ Q.powersetCard 2) : vertices F ⊆ Q := by
  intro x hx
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hx
  exact (mem_powersetCard.mp (hs hA)).1 ha

theorem vertices_bound (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F)
    (hm : IncreasingOn Q F) (he : 0 < num F 2) (ht : num (robust F) 3 = 0) :
    num F 2 + 1 ≤ (vertices F).card := by
  have hs : level F 2 ⊆ (vertices F).powersetCard 2 := by
    intro A ha
    exact mem_powersetCard.mpr ⟨fun _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩,(level_mem.mp ha).2⟩
  by_cases h : 4 ≤ (vertices F).card
  · have := graph_bound hs hi h
    omega
  have hu := card_le_card hs
  rw [card_powersetCard] at hu
  change num F 2 ≤ _ at hu
  by_contra hn
  have h3 : (vertices F).card = 3 ∧ 3 ≤ num F 2 := by
    interval_cases (vertices F).card <;> norm_num [Nat.choose] at hu ⊢ <;> omega
  have hh := full_triangle h3.1 hs h3.2 hm (vertices_sub (level_sub hf 2))
  exact (card_pos.mpr ⟨_,hh⟩).ne' ht

theorem four_bound (hq : Q.card = 5) (hf : F ⊆ Q.powerset)
    {W : Finset (Fin n)} (hw : W ⊆ Q)
    (hW : ∀ A ∈ level (robust F) 4, W ⊆ A) :
    num (robust F) 4 + W.card ≤ 5 := by
  have sub : level (robust F) 4 ⊆ (Q \ W).image (fun x => Q.erase x) := by
    intro A ha
    have hs := mem_powerset.mp (hf (robust_sub F (level_mem.mp ha).1))
    have hc := (level_mem.mp ha).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q \ A).card by rw [card_sdiff_of_subset hs]; omega)
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h => hn (hW A ha h)⟩,?_⟩
    exact (eq_of_subset_of_card_le (subset_erase.mpr ⟨hs,hn⟩)
      (by rw [card_erase_of_mem hx]; omega)).symm
  have h := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset hw] at h
  have := card_le_card hw
  unfold num
  omega

theorem pair_triple (hq : Q.card = 5) (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F) :
    num F 2 + num F 3 ≤ 10 := by
  let C := (level F 2).image (Q \ ·)
  have he : C.card = num F 2 := by
    apply card_image_of_injOn
    intro A ha B hb eq
    have h (A) (ha : A ∈ level F 2) : Q \ (Q \ A) = A := by
      have h := mem_powerset.mp (hf (level_mem.mp ha).1)
      ext x; simp; grind
    exact (h A ha).symm.trans ((congrArg (Q \ ·) eq).trans (h B hb))
  have hd : Disjoint C (level F 3) := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,hb',rfl⟩ := mem_image.mp ha
    have h := hi _ (level_mem.mp hb).1 _ (level_mem.mp hb').1
    simp at h
  have hs : C ∪ level F 3 ⊆ Q.powersetCard 3 := by
    refine union_subset ?_ (level_sub hf _)
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (level_sub hf _ hb)
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hq,hc]⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,he,card_powersetCard,hq] at h
  exact h

theorem triangle_edges (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F)
    (hy : Y ∈ level (robust F) 3) : level F 2 = Y.powersetCard 2 := by
  apply Subset.antisymm (all_edges hf hi hy)
  intro A ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  have hY := (level_mem.mp hy).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Y \ A).card by rw [card_sdiff_of_subset hs]; omega)
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have e := eq_of_subset_of_card_le (subset_erase.mpr ⟨hs,hn⟩)
    (by rw [card_erase_of_mem hx]; omega)
  exact level_mem.mpr ⟨e.symm ▸ (robust_mem.mp (level_mem.mp hy).1).2 x hx,hc⟩

theorem triangle_vertices (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F)
    (hy : Y ∈ level (robust F) 3) : vertices F = Y := by
  apply Subset.antisymm (vertices_sub (all_edges hf hi hy))
  intro x hx
  have hc := (level_mem.mp hy).2
  obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < (Y.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨hn,hy'⟩ := mem_erase.mp hy'
  exact mem_biUnion.mpr ⟨Y.erase y,by
    rw [triangle_edges hf hi hy]
    exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hy',hc]⟩,
    mem_erase.mpr ⟨hn.symm,hx⟩⟩

theorem triangle_model (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting 1 F)
    (hm : IncreasingOn Q F) (hs : ShiftedIn Q F) (hy : Y ∈ level (robust F) 3) :
    InitialIn Y Q ∧ ∀ A ⊆ Q, A ∈ F ↔ 2 ≤ (A ∩ Y).card := by
  have e := triangle_edges hf hi hy
  have hY := mem_powerset.mp (hf (robust_sub _ (level_mem.mp hy).1))
  constructor
  · refine ⟨hY,?_⟩
    intro x hx y hy'
    obtain ⟨hyq,hn⟩ := mem_sdiff.mp hy'
    by_contra! h
    have lt := lt_of_le_of_ne h (by rintro rfl; contradiction)
    rw [← triangle_vertices hf hi hy] at hx
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    change x ∈ A at hx
    have hA := (mem_powersetCard.mp (e ▸ ha : A ∈ Y.powersetCard 2)).1
    have hn' : y ∉ A := fun h => hn (hA h)
    obtain ⟨ha,hc⟩ := level_mem.mp ha
    have hB : insert y (A.erase x) ∈ level F 2 := level_mem.mpr
      ⟨hs _ ha _ hyq _ hx lt hn',by rw [card_insert_of_notMem
        (fun h => hn' (mem_of_mem_erase h)),card_erase_of_mem hx,hc]⟩
    rw [e] at hB
    exact hn ((mem_powersetCard.mp hB).1 (mem_insert_self _ _))
  intro A ha
  constructor
  · intro h
    rw [inter_comm]
    exact clique_hits hi (level_clique hf hy) h
  intro h
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq h
  have hb : B ∈ level F 2 := e.symm ▸ mem_powersetCard.mpr ⟨hB.trans inter_subset_right,hc⟩
  exact hm _ (level_mem.mp hb).1 _ ha (hB.trans inter_subset_left)

end
end FranklWangUniform.Local
