module

public import OrdinaryDiversity.Shadow
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

open Finset Finset.Colex
namespace FranklWang
variable {n r k l : ℕ} {F : Family n}

theorem segment {F : Family n} (h : IsInitSeg F r) (hk : k ≤ #F) :
    ∃ C : Family n, IsInitSeg C r ∧ #C = k := by
  by_cases e : k = #F
  · exact ⟨F,h,e.symm⟩
  obtain ⟨X,hx,hm⟩ := exists_max_image F toColex (card_pos.mp (by omega))
  have he := card_erase_of_mem hx
  have g : IsInitSeg (F.erase X) r := by
    refine ⟨fun A hA => h.1 (mem_erase.mp hA).2, ?_⟩
    intro A B ha hb
    have m := (mem_erase.mp ha).2
    exact mem_erase.mpr ⟨by rintro rfl; exact (not_lt_of_ge (hm A m)) hb.1,h.2 m hb⟩
  exact segment g (by omega)
termination_by #F
decreasing_by omega

theorem colex_block (hk : k ≤ n) :
    ∃ U : Finset (Fin n), #U = k ∧ IsInitSeg (powersetCard r U) r := by
  let U : Finset (Fin n) := attachFin (range k) (fun m hm => (mem_range.mp hm).trans_le hk)
  refine ⟨U,by simp [U],Set.sized_powersetCard _ _,?_⟩
  intro A B ha hb
  refine mem_powersetCard.mpr ⟨fun x hx => ?_,hb.2⟩
  have h : toColex (image Fin.val B) < toColex (image Fin.val A) :=
    (toColex_image_lt_toColex_image Fin.val_strictMono).mpr hb.1
  rw [mem_attachFin,mem_range]
  apply Colex.forall_lt_mono h.le _ x.val (mem_image.mpr ⟨x,hx,rfl⟩)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  simpa [U] using (mem_powersetCard.mp ha).1 hz

theorem local_ratio {U : Finset (Fin n)} (h : F ⊆ powersetCard r U)
    (hl : l ≤ r) :
    #F * r.choose l ≤ #(shadow^[r-l] F) * (#U-l).choose (r-l) := by
  let inst : DecidableRel ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop) :=
    fun _ _ => Classical.dec _
  apply card_mul_le_card_mul' (· ⊆ ·)
  · intro A ha
    have hc := (mem_powersetCard.mp (h ha)).2
    rw [← hc,← card_powersetCard]
    apply card_le_card
    intro B hb
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hb
    exact (mem_bipartiteBelow _).mpr
      ⟨mem_shadow_iterate_iff_exists_mem_card_add.mpr ⟨A,ha,hs,by omega⟩,hs⟩
  intro B hb
  obtain ⟨A,ha,hs,hc⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hb
  obtain ⟨hu,he⟩ := mem_powersetCard.mp (h ha)
  have eq : #B = l := by omega
  rw [← eq,← card_sdiff_of_subset (hs.trans hu),← card_powersetCard]
  apply card_le_card_of_injOn (fun X => X \ B)
  · intro X hx
    obtain ⟨hx,hb'⟩ := (mem_bipartiteAbove _).mp hx
    obtain ⟨g,e⟩ := mem_powersetCard.mp (h hx)
    exact mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff g (Subset.refl _),
      by rw [card_sdiff_of_subset hb',e]⟩
  intro X hx Y hy g
  have a := ((mem_bipartiteAbove _).mp hx).2
  have b := ((mem_bipartiteAbove _).mp hy).2
  change X \ B = Y \ B at g
  ext i
  have := Finset.ext_iff.mp g i
  simp at this
  grind

/-- Ratio form needed for the opposite traces. An integer colex comparison
and a double count suffice, including when r = k or l = r. -/
theorem shadow_ratio (hl : 0 < l) (hlr : l ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    (hf : uniform F r) (hc : #(shadow^[r-l] F) ≤ k.choose l) :
    #F * k.choose l ≤ #(shadow^[r-l] F) * k.choose r := by
  obtain ⟨U,hu,hinit⟩ := colex_block (r := r) hkn
  have full : IsInitSeg (powersetCard r (univ : Finset (Fin n))) r :=
    ⟨Set.sized_powersetCard _ _,fun _ _ _ h => mem_powersetCard.mpr ⟨subset_univ _,h.2⟩⟩
  obtain ⟨C,hC,he⟩ := segment (k := #F) full
    (card_le_card (fun A h => mem_powersetCard.mpr ⟨subset_univ _,hf A h⟩))
  have kk : #(shadow^[r-l] C) ≤ #(shadow^[r-l] F) := iterated_kk hf he.le hC
  have sub : C ⊆ powersetCard r U := by
    rcases hC.total hinit with g | g
    · exact g
    have incl : powersetCard l U ⊆ shadow^[r-l] C := by
      intro X hx
      obtain ⟨hs,hx⟩ := mem_powersetCard.mp hx
      obtain ⟨Y,hY,hy,e⟩ := exists_subsuperset_card_eq (n := r) hs (by omega) (by omega)
      exact mem_shadow_iterate_iff_exists_mem_card_add.mpr
        ⟨Y,g (mem_powersetCard.mpr ⟨hy,e⟩),hY,by omega⟩
    have eq := eq_of_subset_of_card_le incl (by rw [card_powersetCard,hu]; exact kk.trans hc)
    intro A ha
    have size : #A = r := hC.1 ha
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, size⟩
    obtain ⟨B,hb,hba,hc⟩ := exists_subsuperset_card_eq (n := l) (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; exact hl) (by omega)
    have m : B ∈ shadow^[r-l] C :=
      mem_shadow_iterate_iff_exists_mem_card_add.mpr ⟨A,ha,hba,by omega⟩
    rw [← eq] at m
    exact (mem_powersetCard.mp m).1 (singleton_subset_iff.mp hb)
  have h := local_ratio sub hlr
  rw [he,hu] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hlr)
  calc
    _ = (#F * r.choose l) * k.choose l := by ac_rfl
    _ ≤ (#(shadow^[r-l] F) * (k-l).choose (r-l)) * k.choose l :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ kk))
    _ = _ := by rw [Nat.mul_assoc _ (k.choose r),Nat.choose_mul hlr]; ac_rfl

end FranklWang
