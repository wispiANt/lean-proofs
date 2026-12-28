module

public import Joined.Location.SuffixRankLaw
public import Joined.Location.UniformOperationComposition
public import Joined.Location.WeightedOperationOrder

@[expose] public section

namespace Window.Location

open Finset

private theorem retained_succ_complement {M : ℕ} (Y : Row (M+1))
    (hY : Y.card = M) : ∃ z : Fin (M+1), ({z}:Row (M+1))ᶜ = Y := by
  have h : Yᶜ.card = 1 := by rw [card_compl,Fintype.card_fin,hY]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  exact ⟨z,by rw [← hz,compl_compl]⟩

/-- Contraction on the full prefix agrees with the uniform
increasing-embedding kernel. -/
theorem uniform_contraction_eq_insertion {M : ℕ} (f : Test (M+1)) :
    prefixContraction univ f = insertionTest f := by
  ext X
  unfold prefixContraction insertionTest
  rw [Nat.choose_succ_self_right,card_univ,Fintype.card_fin]
  congr 1
  let R (z : Fin (M+1)) : ↥(slice (M+1) M) :=
    ⟨({z}:Row (M+1))ᶜ,mem_slice.mpr (by simp [card_compl])⟩
  apply sum_bij (fun z _ => R z)
  · intro z _
    exact mem_attach _ _
  · intro z _ y _ he
    exact singleton_injective (compl_injective (congrArg Subtype.val he))
  · intro Y _
    obtain ⟨z,hz⟩ := retained_succ_complement Y.val (mem_slice.mp Y.property)
    exact ⟨z,mem_univ _,Subtype.ext hz⟩
  · intro z _
    have hZ : (({z}:Row (M+1))ᶜ).card = M := by simp [card_compl]
    change f (X.map z.succAboveEmb) = f (X.map ((({z}:Row (M+1))ᶜ).orderEmbOfFin hZ).toEmbedding)
    rw [orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb]
    rfl

/-- Expansion on the full suffix agrees on the slice with uniform zero
deletion, including the denominator of the conditional retained law. -/
theorem uniform_expansion_eq_deletion {M d : ℕ} (hd : d ≤ M) (f : Test M)
    (X : Row (M+1)) (hX : X.card = d) :
    suffixExpansion 0 f X = deletionTest d f X := by
  have hC : Xᶜ.card = M+1-d := by rw [card_compl,Fintype.card_fin,hX]
  have hP : prefixCount 0 Xᶜ = 0 := by simp [prefixCount,initialSegment]
  rw [suffix_expansion_eq_zero_average 0 f X (by rw [hP,hC]; omega),hP,Nat.sub_zero,hC]
  unfold deletionTest
  have hCh : (M+1-d).choose (M-d) = M+1-d := by
    rw [show M+1-d = (M-d)+1 by omega,Nat.choose_succ_self_right]
  rw [hCh]
  congr 1
  simp only [Nat.zero_le,true_and]
  apply sum_bij (fun z _ => ({z}:Row (M+1))ᶜ)
  · intro z hz
    exact mem_filter.mpr ⟨mem_slice.mpr (by simp [card_compl]), by
      intro x hx
      have hZ := (mem_filter.mp hz).2
      simpa only [mem_compl,mem_singleton] using (show x ≠ z from fun e => hZ (e ▸ hx))⟩
  · intro z _ y _ he
    exact singleton_injective (compl_injective he)
  · intro I hI
    obtain ⟨hCard,hSub⟩ := mem_filter.mp hI
    obtain ⟨z,hz⟩ := retained_succ_complement I (mem_slice.mp hCard)
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,hz⟩
    intro hzX
    have h := hSub hzX
    rw [← hz,mem_compl,mem_singleton] at h
    exact h rfl
  · intro z _
    have hz : (({z}:Row (M+1))ᶜ).card = M := by simp [card_compl]
    rw [dite_eq_left hz]
    congr 1
    unfold deleteAt compression
    rw [orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb]
    rfl

end Window.Location
