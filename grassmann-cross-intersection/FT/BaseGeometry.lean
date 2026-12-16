module

public import FT.RigidityGeometry

@[expose] public section

/-! Geometric elimination of the exceptional equality case in unequal ranks. -/
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l : ℕ}

private theorem full_of_subset {α : Type} [Fintype α] {F G : Finset α}
    (hne : F.Nonempty) (hs : F ⊆ G) (he : dens F = dens G) : F = G := by
  obtain ⟨x, _⟩ := hne
  have : Nonempty α := ⟨x⟩
  have hpos : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Finset.eq_of_subset_of_card_le hs
  unfold dens at he
  have : (G.card : ℝ) = F.card := (div_left_inj' hpos.ne').mp he.symm
  exact_mod_cast this.le

theorem self_cross_lines (F : Finset (Gr K V 1)) (hne : F.Nonempty)
    (hc : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val) :
    ∃ P : Gr K V 1, F = star 1 P.val := by
  obtain ⟨P, hp⟩ := hne
  refine ⟨P, ?_⟩
  ext A
  simp only [star, mem_filter, mem_univ, true_and]
  exact ⟨fun h => Classical.byContradiction fun hn => hc P hp A h (Rigid.pt_disj hn),
    fun h => Rigid.point_le h ▸ hp⟩

theorem inside_cross_dim {B D : Submodule K V}
    (hc : ∀ A ∈ inside k D, ¬ Disjoint A.val B) :
    finrank K D < k + finrank K (D ⊓ B : Submodule K V) := by
  obtain ⟨C, hc'⟩ := exists_isCompl (D ⊓ B : Submodule K V)
  have hs : (D ⊓ C) ⊔ (D ⊓ B) = D := by
    rw [sup_comm, inf_comm D C, ← sup_inf_assoc_of_le _ (show D ⊓ B ≤ D from inf_le_left),
      hc'.codisjoint.eq_top, top_inf_eq]
  have hd : Disjoint (D ⊓ C) (D ⊓ B) := hc'.disjoint.symm.mono_left inf_le_right
  have he := Rigid.sup_dim hd
  rw [hs] at he
  by_contra! hn
  obtain ⟨A, hA⟩ := Rigid.below (D ⊓ C) (show k ≤ finrank K (D ⊓ C : Submodule K V) by omega)
  have ha : A.val ≤ D := hA.trans inf_le_left
  apply hc A (by simpa [inside] using ha)
  have h := (hd.mono_left hA).eq_bot
  rw [← inf_assoc, inf_eq_left.mpr ha] at h
  exact disjoint_iff.mpr h

theorem inside_cross (G : Finset (Gr K V l)) (hG : G.Nonempty)
    (D : Submodule K V) (hD : finrank K D + 1 = finrank K V)
    (hl : l ≤ k) (hn : 2*k ≤ finrank K V)
    (hc : ∀ A ∈ inside k D, ∀ B ∈ G, ¬ Disjoint A.val B.val)
    (he : dens (inside k D) = qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V))
    (hg : dens G = qnum (Fintype.card K) l / qnum (Fintype.card K) (finrank K V)) :
    k = l ∧ 2*k = finrank K V ∧ G = inside l D := by
  have h : ∀ B ∈ G, k = l ∧ 2*k = finrank K V ∧ B.val ≤ D := by
    intro B hB
    have hd := inside_cross_dim (k := k) (B := B.val) (D := D)
      (fun A ha => hc A ha B hB)
    have hm := Submodule.finrank_mono (show D ⊓ B.val ≤ B.val from inf_le_right)
    rw [B.property] at hm
    refine ⟨by omega, by omega, ?_⟩
    exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right
      (show finrank K (D ⊓ B.val : Submodule K V) = finrank K B.val by rw [B.property]; omega))
  obtain ⟨B, hB⟩ := hG
  obtain ⟨e, en, _⟩ := h B hB
  refine ⟨e, en, full_of_subset ⟨B, hB⟩ ?_ ?_⟩
  · intro A hA
    simpa [inside] using (h A hA).2.2
  · subst l
    exact hg.trans he.symm

theorem star_cross (G : Finset (Gr K V l)) (hG : G.Nonempty)
    (P : Gr K V 1) (hk : 1 ≤ k) (hn : l + k ≤ finrank K V)
    (hc : ∀ A ∈ star k P.val, ∀ B ∈ G, ¬ Disjoint A.val B.val)
    (he : dens G = dens (star l P.val)) : G = star l P.val := by
  refine full_of_subset hG ?_ he
  intro B hB
  simp only [star, mem_filter, mem_univ, true_and]
  by_contra hp
  obtain ⟨A, ha, hd⟩ := Rigid.extend_disjoint (P := P) (A := B.val) hp hk
    (by rw [B.property]; exact hn)
  exact hc A (by simpa [star] using ha) B hB hd.symm

end FT
