module

public import NearHalf.Ranks

@[expose] public section

/-! Sharp Sperner theorem including equality, from weighted chain hits. -/
open EF Finset
namespace NearHalf
variable {n j : ℕ} {F : Family n}

theorem consecutive_path {X Y : PointSet n} (h : X ⊆ Y) (hx : X.card = j)
    (hy : Y.card = j+1) : ∃ σ, path σ j = X ∧ path σ (j+1) = Y := by
  obtain ⟨σ,hσ⟩ := path_through X
  rw [hx] at hσ
  obtain ⟨a,ha,ea⟩ := exists_eq_insert_iff.mpr (show X ⊆ path σ (j+1) ∧
      X.card+1 = (path σ (j+1)).card from
    ⟨hσ ▸ path_mono σ (Nat.le_succ j),by rw [path_size _ (hy ▸ card_finset_fin_le Y),hx]⟩)
  obtain ⟨b,hb,eb⟩ := exists_eq_insert_iff.mpr ⟨h,by omega⟩
  let τ := Equiv.swap a b
  have fix : X.map τ.toEmbedding = X := by
    apply eq_of_subset_of_card_le _ (card_map _).ge
    intro z hz
    obtain ⟨x,hx',rfl⟩ := mem_map.mp hz
    change Equiv.swap a b x ∈ X
    rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
    exact hx'
  have eq (i) : path (σ.trans τ) i = (path σ i).map τ.toEmbedding := by
    rw [path,path,renameSet,renameSet,map_map]; rfl
  refine ⟨σ.trans τ,by rw [eq,hσ,fix],?_⟩
  rw [eq,← ea,map_insert,fix,show τ.toEmbedding a = b from Equiv.swap_apply_left _ _,eb]

theorem exchange_full (ne : ∃ X ∈ F, X.card = j)
    (step : ∀ X ∈ F, X.card = j → ∀ Y : PointSet n, Y.card = j → (X ∪ Y).card ≤ j+1 → Y ∈ F) :
    level n j ⊆ F := by
  intro Y hy
  rw [mem_level] at hy
  obtain ⟨Z,hz,he⟩ := ne
  obtain ⟨X,hx,high⟩ := exists_max_image (F.filter fun X => X.card = j)
    (fun X => (X ∩ Y).card) ⟨Z,mem_filter.mpr ⟨hz,he⟩⟩
  obtain ⟨mem,size⟩ := mem_filter.mp hx
  by_cases h : Y ⊆ X
  · rwa [eq_of_subset_of_card_le h (by omega)]
  obtain ⟨b,hb,out⟩ := not_subset.mp h
  have no : ¬ X ⊆ Y := fun s => out ((eq_of_subset_of_card_le s (by omega)).symm ▸ hb)
  obtain ⟨a,ha,miss⟩ := not_subset.mp no
  let W := insert b (X.erase a)
  have hw : W.card = j := by
    rw [show W = insert b (X.erase a) from rfl,card_insert_of_notMem
      (fun h => out (mem_erase.mp h).2),card_erase_add_one ha,size]
  have small : (X ∪ W).card ≤ j+1 := by
    rw [← size,← card_insert_of_notMem out]
    apply card_le_card
    exact union_subset (subset_insert _ _) (insert_subset_insert _ (erase_subset _ _))
  have bound := high W (mem_filter.mpr ⟨step X mem size W hw small,hw⟩)
  have inc : insert b (X ∩ Y) ⊆ W ∩ Y := by
    intro z h
    rcases mem_insert.mp h with rfl|h
    · exact mem_inter.mpr ⟨mem_insert_self _ _,hb⟩
    obtain ⟨g,k⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,g⟩),k⟩
  have c := (card_le_card inc).trans bound
  rw [card_insert_of_notMem (fun h => out (mem_inter.mp h).1)] at c
  omega

theorem sperner (ha : Antichain F) :
    F.card ≤ central n ∧ (central n ≤ F.card →
      F = level n (n/2) ∨ F = level n (mid n)) := by
  have p := central_pos n
  have b (σ : Equiv.Perm (Fin n)) : weight F σ ≤ (central n:ℝ) := by
    rcases weight_cases ha σ with e|⟨j,_,_,e⟩
    · rw [e]; positivity
    rw [e]; exact_mod_cast Nat.choose_le_middle _ _
  have bound : F.card ≤ central n := by
    have e := mean_mono (s := univ) (fun σ _ => b σ)
    rw [weight_mean,mean_const univ_nonempty] at e
    exact_mod_cast e
  refine ⟨bound,fun h => ?_⟩
  have hits (σ : Equiv.Perm (Fin n)) : path σ (n/2) ∈ F ∨ path σ (mid n) ∈ F := by
    have w := mean_strict (s := univ) (fun σ _ => b σ)
      (by rw [weight_mean]; exact_mod_cast h) (mem_univ σ)
    rcases weight_cases ha σ with e|⟨j,hj,g,e⟩
    · rw [e] at w; exact (ne_of_lt (by exact_mod_cast p : (0:ℝ) < central n) w).elim
    rw [e] at w
    rcases middle_eq hj (by exact_mod_cast w) with rfl|rfl
    · exact Or.inl g
    · exact Or.inr g
  by_cases ne : ∃ X ∈ F, X.card = n/2
  · left
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_level]; exact bound)
    apply exchange_full ne
    intro X hx ex Y ey le
    by_cases eq : X = Y
    · rwa [← eq]
    have lt : n/2 < (X ∪ Y).card := by
      by_contra! no
      have a := eq_of_subset_of_card_le (subset_union_left (s₂ := Y) (s₁ := X)) (by omega)
      have b := eq_of_subset_of_card_le (show Y ⊆ X ∪ Y from subset_union_right) (by omega)
      exact eq (a.trans b.symm)
    obtain ⟨σ,hσ,e⟩ := consecutive_path (show Y ⊆ X ∪ Y from subset_union_right) ey (by omega)
    rcases hits σ with hit|hit
    · rwa [← hσ]
    by_cases odd : mid n = n/2
    · rwa [odd,hσ] at hit
    rw [show mid n = n/2+1 by unfold mid at *; omega,e] at hit
    have he := ha _ hx _ hit subset_union_left
    exact (lt.ne (ex.symm.trans (congrArg card he))).elim
  right
  symm
  apply eq_of_subset_of_card_le _ (by rw [card_level,mid_choose]; exact bound)
  intro Y hy
  obtain ⟨σ,hσ⟩ := path_through Y
  rw [mem_level] at hy
  rw [hy] at hσ
  exact hσ ▸ ((hits σ).resolve_left (fun e => ne ⟨_,e,path_size _ (by omega)⟩))

end NearHalf
