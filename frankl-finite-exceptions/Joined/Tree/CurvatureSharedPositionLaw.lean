module

public import Joined.MergerOverlapAverage
public import Joined.MergerPoolSampling

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

theorem curvature_overlap_one_label {n k : ℕ} (X : Row n) (hk : 0 < k)
    (G : Row n → Fin n → ℝ) :
    (𝔼 Y ∈ overlapSlice X k 1, ∑ x ∈ X ∩ Y, G Y x) =
      𝔼 x ∈ X, 𝔼 T ∈ Xᶜ.powersetCard (k-1), G (insert x T) x := by
  classical
  rw [← expect_product' X (Xᶜ.powersetCard (k-1)) (fun x T => G (insert x T) x)]
  symm
  refine expect_nbij (fun p : Fin n × Row n => insert p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hx,hT⟩ := mem_product.mp hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
    have hn : p.1 ∉ p.2 := fun h => (mem_compl.mp (hsub h)) hx
    have hi : X ∩ insert p.1 p.2 = {p.1} := by
      ext x
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,he | h'⟩
        · exact he
        · exact False.elim ((mem_compl.mp (hsub h')) h)
      · rintro rfl
        exact ⟨hx,Or.inl rfl⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem hn,hcard]; omega⟩,
      by rw [hi,card_singleton]⟩
  · intro p hp
    obtain ⟨hx,hT⟩ := mem_product.mp hp
    have hsub := (mem_powersetCard.mp hT).1
    have hi : X ∩ insert p.1 p.2 = {p.1} := by
      ext x
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,he | h'⟩
        · exact he
        · exact False.elim ((mem_compl.mp (hsub h')) h)
      · rintro rfl
        exact ⟨hx,Or.inl rfl⟩
    rw [hi,sum_singleton]
  · intro p hp q hq he
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    change insert p.1 p.2 = insert q.1 q.2 at he
    have h₁ : p.1 = q.1 := by
      have hmem := mem_insert_self p.1 p.2
      rw [he,mem_insert] at hmem
      exact hmem.resolve_right (fun h => (mem_compl.mp ((mem_powersetCard.mp hq₂).1 h)) hp₁)
    have hp' : p.1 ∉ p.2 := fun h => (mem_compl.mp ((mem_powersetCard.mp hp₂).1 h)) hp₁
    have hq' : p.1 ∉ q.2 := fun h => (mem_compl.mp ((mem_powersetCard.mp hq₂).1 h)) hp₁
    refine Prod.ext h₁ ?_
    rw [← h₁] at he
    simpa only [erase_insert hp',erase_insert hq'] using congrArg (fun T => T.erase p.1) he
  · intro Y hY
    obtain ⟨hY',hi⟩ := mem_filter.mp hY
    obtain ⟨x,hx⟩ := card_eq_one.mp hi
    have hx' : x ∈ X ∩ Y := by rw [hx]; exact mem_singleton_self x
    have hsub : Y.erase x ⊆ Xᶜ := by
      intro z hz
      rw [mem_compl]
      intro h
      have hh : z ∈ X ∩ Y := mem_inter.mpr ⟨h,(mem_erase.mp hz).2⟩
      rw [hx,mem_singleton] at hh
      exact (mem_erase.mp hz).1 hh
    exact ⟨(x,Y.erase x),mem_product.mpr ⟨(mem_inter.mp hx').1,
      mem_powersetCard.mpr ⟨hsub,by rw [card_erase_of_mem (mem_inter.mp hx').2,(mem_powersetCard.mp hY').2]⟩⟩,
      insert_erase (mem_inter.mp hx').2⟩

/-- The marked shared position is the only label common to both
rows, and disintegrates as a uniform label of the first row. -/
theorem curvature_overlapping_positions_law {n k l : ℕ} {A B : Row n} {x : Fin n}
    (hA : A ∈ slice n k) (hB : B ∈ slice n l) (hl : 0 < l) (hx : A ∩ B = {x})
    (F : Row n → Row n → Fin n → ℝ) :
    (𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B) (p x)) =
      𝔼 X ∈ slice n k, 𝔼 y ∈ X, 𝔼 T ∈ Xᶜ.powersetCard (l-1), F X (insert y T) y := by
  have hkn : k ≤ n := by simpa [(mem_powersetCard.mp hA).2] using card_le_univ A
  have h₁ : (A ∩ B).card = 1 := by rw [hx,card_singleton]
  have he (p : Equiv.Perm (Fin n)) : (p • A) ∩ (p • B) = {p x} := by
    rw [← smul_finset_inter,hx]
    change ({x} : Row n).image p = {p x}
    rw [image_singleton]
  rw [expect_congr rfl (g := fun p => ∑ y ∈ (p • A) ∩ (p • B), F (p • A) (p • B) y)
    (fun p _ => by rw [he,sum_singleton]),
    uniform_permuted_occupancy_pair hA hB h₁ (fun p => ∑ y ∈ p.1 ∩ p.2, F p.1 p.2 y),
    merger_overlap_pair_expectation hkn]
  exact expect_congr rfl fun X _ => curvature_overlap_one_label X hl (F X)

end WindowTree
