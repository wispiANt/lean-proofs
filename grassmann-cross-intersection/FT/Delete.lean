module

public import FT.Base
public import FT.Telescope

@[expose] public section

/-! Base case and deletion stage of the induction. -/
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {i j : ι}

local notation "n" => finrank K V

theorem Critical.two (H : Critical F S) (hr : S.card = 2)
    (hk : ∀ i ∈ S, 2*k i ≤ n) : Full F S ∨ Exception F S := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hr
  have hi : i ∈ ({i,j} : Finset ι) := by simp
  have hj : j ∈ ({i,j} : Finset ι) := by simp
  have hc : ∀ A ∈ F i, ∀ B ∈ F j, ¬ Disjoint A.val B.val := by
    intro A hA B hB h
    have hpos := (H.pair_bounds hi hj hij.symm hA hB).1
    rw [h.eq_bot, finrank_bot] at hpos
    omega
  obtain ⟨hle,heq⟩ := two_family _ _ (H.rank i hi).1 (H.rank j hj).1 (hk i hi) (hk j hj) hc
  have hl := H.large
  rw [prod_pair hij] at hl
  rcases heq (le_antisymm hle hl) with ⟨P,h1,h2⟩|⟨e,e',D,hD,h1,h2⟩
  · left
    refine ⟨P, fun t ht => ?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  · right
    refine ⟨hr,D,hD,fun t ht => ?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ⟨e',h1⟩
    · exact ⟨by omega,h2⟩

private lemma common_rank {a : ℕ} (G : Finset (Gr K V a)) (ha : 0 < a) (han : a < n)
    (he : ratio G = 1) (B : Submodule K V) (hg : ∀ A ∈ G, B ≤ A.val) :
    finrank K B ≤ 1 := by
  by_contra! h
  obtain ⟨P,hP⟩ := Rigid.below B (show 1 ≤ finrank K B by omega)
  have hs : G ⊆ star a P.val := fun A hA => (star_iff P _).mpr (hP.trans (hg A hA))
  rw [ratio_card G han.le P, div_eq_one_iff_eq (star_pos P ha han.le).ne'] at he
  have heq := eq_of_subset_of_card_le hs (by exact_mod_cast he.ge)
  have hn : ¬ B ≤ P.val := fun h' => by
    have := Submodule.finrank_mono h'
    rw [P.property] at this
    omega
  obtain ⟨Q,hQ,hQ'⟩ := Rigid.line_in hn
  apply hQ'
  apply star_sep (P.property.le.trans ha) han
  rw [← heq]
  exact fun A hA => hQ.trans (hg A hA)

/-- A hyperplane pair forces every member of the omitted slot to
contain a whole member of the pair. At density one star this forces
rank one in the pair, so the hyperplane already is a center. -/
private lemma Critical.exception_delete (H : Critical F S) (hi : i ∈ S)
    (hei : ratio (F i) = 1) (hex : Exception F (S.erase i)) : Full F (S.erase i) := by
  obtain ⟨hr,D,hD,h⟩ := hex
  obtain ⟨j,l,hjl,he⟩ := card_eq_two.mp hr
  have hj : j ∈ S.erase i := by rw [he]; simp
  have hl : l ∈ S.erase i := by rw [he]; simp
  obtain ⟨hj1,hj2⟩ := h j hj
  obtain ⟨hl1,hl2⟩ := h l hl
  obtain ⟨B,hB⟩ := H.ne (mem_of_mem_erase hj)
  have hB' (A) (ha : A ∈ F i) : B.val ≤ A.val := by
    have ht := H.pair hi (mem_of_mem_erase hj) (mem_erase.mp hj).1 ha hB
    have hc : ∀ C ∈ inside (k l) D, ¬ Disjoint C.val (A.val ⊓ B.val) := by
      intro C hc hd
      have hl' : l ∈ (S.erase i).erase j := mem_erase.mpr ⟨hjl.symm,hl⟩
      have ht' := ht.fix hl' (show C ∈ F l by rwa [hl2])
      have hp := ht'.pos fun _ ht => H.ne
        (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ht)))
      rw [hd.symm.eq_bot, finrank_bot] at hp
      omega
    have hm := inside_cross_dim hc
    have he' := Submodule.finrank_mono
      (show D ⊓ (A.val ⊓ B.val) ≤ A.val ⊓ B.val from inf_le_right)
    have hm' := Submodule.finrank_mono (show A.val ⊓ B.val ≤ B.val from inf_le_right)
    have := B.property
    exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right
      (show finrank K (A.val ⊓ B.val : Submodule K V) = finrank K B.val by omega))
  have hrk := common_rank _ (H.rank i hi).1 (H.rank i hi).2 hei _ hB'
  rw [B.property] at hrk
  have := (H.rank j (mem_of_mem_erase hj)).1
  have hd : finrank K D = 1 := by omega
  refine ⟨⟨D,hd⟩, fun t ht => ?_⟩
  obtain ⟨ht1,ht2⟩ := h t ht
  rw [ht2]
  ext A
  have heq : finrank K A.val = finrank K D := by rw [A.property]; omega
  simp only [inside,star,mem_filter,mem_univ,true_and]
  exact ⟨fun h => (Submodule.eq_of_le_of_finrank_eq h heq).ge,
    fun h => (Submodule.eq_of_le_of_finrank_eq h heq.symm).ge⟩

theorem Critical.delete (H : Critical F S) (hr : 3 ≤ S.card)
    (ih : ∀ i ∈ S, Critical F (S.erase i) → Full F (S.erase i) ∨ Exception F (S.erase i)) :
    Full F S := by
  have he (i) (hi : i ∈ S) (hd : Critical F (S.erase i)) :=
    extremal_ratios (ih i hi hd) hd.rank
  have hd (i) (hi : i ∈ S) (h : ratio (F i) ≤ 1) : Critical F (S.erase i) := by
    apply H.erase hi
    have hl := H.large
    rw [← mul_prod_erase _ _ hi] at hl
    exact hl.trans (mul_le_of_le_one_left (prod_nonneg fun _ _ => ratio_nonneg _) h)
  have hall (i) (hi : i ∈ S) : ratio (F i) ≤ 1 := by
    by_contra! hx
    have ht (j) (hj : j ∈ S.erase i) : 1 ≤ ratio (F j) := by
      by_contra! hy
      have hj' := mem_of_mem_erase hj
      have hi' := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
      exact hx.ne (he j hj' (hd j hj' hy.le) i hi').symm
    have hd' := H.erase hi (one_le_prod₀ ht)
    obtain ⟨j,hj,hji⟩ := exists_mem_ne (by omega : 1 < S.card) i
    have hj' := he i hi hd' j (mem_erase.mpr ⟨hji,hj⟩)
    exact hx.ne (he j hj (hd j hj hj'.le) i (mem_erase.mpr ⟨hji.symm,hi⟩)).symm
  have full (i) (hi : i ∈ S) : Full F (S.erase i) := by
    rcases ih i hi (hd i hi (hall i hi)) with h|h
    · exact h
    obtain ⟨j,hj,hji⟩ := exists_mem_ne (by omega : 1 < S.card) i
    exact H.exception_delete hi (he j hj (hd j hj (hall j hj)) i
      (mem_erase.mpr ⟨hji.symm,hi⟩)) h
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨P,hP⟩ := full i hi
  obtain ⟨Q,hQ⟩ := full j hj
  obtain ⟨l,hl,hlj⟩ := exists_mem_ne (show 1 < (S.erase i).card by
    rw [card_erase_of_mem hi]; omega) j
  have hl' := mem_of_mem_erase hl
  have hpq := star_unique (H.rank l hl').1 (H.rank l hl').2
    ((hP l hl).symm.trans (hQ l (mem_erase.mpr ⟨hlj,hl'⟩)))
  subst Q
  refine ⟨P,fun t ht => ?_⟩
  by_cases h : t = i
  · subst t; exact hQ i (mem_erase.mpr ⟨hij,hi⟩)
  · exact hP t (mem_erase.mpr ⟨h,ht⟩)

end FT
