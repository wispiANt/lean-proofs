module

public import Joined.PoolFiniteComposition
public import Joined.PoolPatternCoupling

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

def poolRowPair (M k L : ℕ) : Finset (Row M × Row M) :=
  (slice M L ×ˢ slice M k).filter fun b => b.2 ⊆ b.1

def levelRows {M : ℕ} (g : Fin M → PoolLevel) : Row M × Row M :=
  (membershipRow (levelIsPool ∘ g), membershipRow (selectedMembership ∘ g))

def rowsLevel {M : ℕ} (b : Row M × Row M) (j : Fin M) : PoolLevel :=
  if j ∈ b.2 then 0 else if j ∈ b.1 then 1 else 2

theorem level_rows_subset {M : ℕ} (g : Fin M → PoolLevel) : (levelRows g).2 ⊆ (levelRows g).1 := by
  intro j hj
  simpa only [levelRows, membershipRow, mem_filter, mem_univ, true_and, Function.comp_apply,
    selectedMembership, levelIsPool, decide_eq_true_eq] using
    (show g j ≠ 2 by
      have he : g j = 0 := by
        simpa only [levelRows, membershipRow, mem_filter, mem_univ, true_and, Function.comp_apply,
          selectedMembership, decide_eq_true_eq] using hj
      simp [he])

theorem level_rows_inverse {M : ℕ} (g : Fin M → PoolLevel) : rowsLevel (levelRows g) = g := by
  ext j
  simp only [rowsLevel, levelRows, membershipRow, mem_filter, mem_univ, true_and, Function.comp_apply,
    selectedMembership, levelIsPool, decide_eq_true_eq]
  generalize g j = x
  fin_cases x <;> decide

theorem rows_level_inverse {M : ℕ} (b : Row M × Row M) (hb : b.2 ⊆ b.1) :
    levelRows (rowsLevel b) = b := by
  apply Prod.ext
  · apply Finset.ext
    intro j
    change j ∈ membershipRow (levelIsPool ∘ rowsLevel b) ↔ _
    rw [membershipRow, mem_filter]
    simp only [mem_univ, true_and, Function.comp_apply, levelIsPool, rowsLevel]
    by_cases h₂ : j ∈ b.2
    · simp [h₂, hb h₂]
    · by_cases h₁ : j ∈ b.1 <;> simp [h₁,h₂]
  · apply Finset.ext
    intro j
    change j ∈ membershipRow (selectedMembership ∘ rowsLevel b) ↔ _
    rw [membershipRow, mem_filter]
    simp only [mem_univ, true_and, Function.comp_apply, selectedMembership, rowsLevel]
    by_cases h₁ : j ∈ b.1 <;> by_cases h₂ : j ∈ b.2 <;> simp [h₁,h₂]

def poolLevelSlice (M k L : ℕ) : Finset (Fin M → PoolLevel) :=
  univ.filter fun g => membershipCount (selectedMembership ∘ g) = k ∧ membershipCount (levelIsPool ∘ g) = L

theorem level_rows_mem {M k L : ℕ} (g : Fin M → PoolLevel) :
    levelRows g ∈ poolRowPair M k L ↔ g ∈ poolLevelSlice M k L := by
  have h := level_rows_subset g
  change membershipRow (selectedMembership ∘ g) ⊆ membershipRow (levelIsPool ∘ g) at h
  simp [poolRowPair, poolLevelSlice, slice, mem_powersetCard, membership_row_card,
    h, levelRows, and_comm]

theorem level_slice_sum {M k L : ℕ} (f : (Fin M → PoolLevel) → ℝ) :
    (∑ b ∈ poolRowPair M k L, f (rowsLevel b)) = ∑ g ∈ poolLevelSlice M k L, f g := by
  refine sum_bij' (fun b _ => rowsLevel b) (fun g _ => levelRows g) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    rw [← level_rows_mem, rows_level_inverse b (mem_filter.mp hb).2]
    exact hb
  · exact fun g hg => (level_rows_mem g).mpr hg
  · exact fun b hb => rows_level_inverse b (mem_filter.mp hb).2
  · exact fun g _ => level_rows_inverse g

theorem row_slice_sum {M k : ℕ} (f : (Fin M → Bool) → ℝ) :
    (∑ a ∈ slice M k, f (rowMembership a)) =
      ∑ x ∈ univ.filter (fun x : Fin M → Bool => membershipCount x = k), f x := by
  refine sum_bij' (fun a _ => rowMembership a) (fun x _ => membershipRow x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    have he : membershipRow (rowMembership a) = a := (membershipEquiv M).apply_symm_apply a
    exact mem_filter.mpr ⟨mem_univ _, by rw [← membership_row_card, he]; exact (mem_powersetCard.mp ha).2⟩
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (membership_row_card x).trans (mem_filter.mp hx).2⟩
  · exact fun a _ => (membershipEquiv M).apply_symm_apply a
  · exact fun x _ => (membershipEquiv M).symm_apply_apply x

theorem pool_row_pair_card (M k L : ℕ) :
    (poolRowPair M k L).card = M.choose L * L.choose k := by
  let T := slice M L
  have he (Q : Row M) (hQ : Q ∈ T) :
      (poolRowPair M k L).filter (fun b => b.1 = Q) =
        (Q.powersetCard k).map ⟨fun Y => (Q,Y), fun _ _ h => congrArg Prod.snd h⟩ := by
    ext b
    rcases b with ⟨P,Y⟩
    simp only [poolRowPair, mem_filter, mem_product, mem_map]
    constructor
    · rintro ⟨⟨⟨_,hY⟩,hsub⟩,rfl⟩
      exact ⟨Y,mem_powersetCard.mpr ⟨hsub,(mem_powersetCard.mp hY).2⟩,rfl⟩
    · rintro ⟨Y',hY',h⟩
      change (Q,Y') = (P,Y) at h
      injection h with hP hY
      subst P
      subst Y
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hY'
      exact ⟨⟨⟨hQ,mem_powersetCard.mpr ⟨subset_univ _,hcard⟩⟩,hsub⟩,rfl⟩
  calc
    _ = ∑ b ∈ poolRowPair M k L, (1 : ℕ) := by simp
    _ = ∑ Q ∈ T, ∑ b ∈ (poolRowPair M k L).filter (fun b => b.1 = Q), (1 : ℕ) :=
      (sum_fiberwise_of_maps_to (g := Prod.fst) (fun b hb => (mem_product.mp (mem_filter.mp hb).1).1) _).symm
    _ = ∑ Q ∈ T, L.choose k := by
      apply sum_congr rfl
      intro Q hQ
      simp [he Q hQ, card_powersetCard, (mem_powersetCard.mp hQ).2]
    _ = _ := by simp [T, slice, card_powersetCard]

def assembleOutcome {M : ℕ} (x : Fin M → Bool) (g : Fin M → PoolLevel) : Fin M → PoolStepOutcome :=
  fun i => (x i,g i)

def outcomeEquiv (M : ℕ) : ((Fin M → Bool) × (Fin M → PoolLevel)) ≃ (Fin M → PoolStepOutcome) where
  toFun p := assembleOutcome p.1 p.2
  invFun h := (Prod.fst ∘ h,Prod.snd ∘ h)
  left_inv p := rfl
  right_inv h := by funext i; exact Prod.eta (h i)

theorem outcome_miss_card {M : ℕ} (x : Fin M → Bool) (g : Fin M → PoolLevel) :
    membershipCount (isPoolMiss ∘ assembleOutcome x g) =
      (sdiff (membershipRow x) (levelRows g).2).card := by
  rw [← membership_row_card]
  congr 1
  ext j
  simp only [isPoolMiss, assembleOutcome, membershipRow, mem_filter, mem_univ, true_and, levelRows,
    Function.comp_apply, mem_sdiff, Bool.and_eq_true, selectedMembership, decide_eq_true_eq]
  exact and_congr_right fun _ => decide_eq_true_iff

theorem pool_level_projection {M : ℕ} (w : (Fin M → PoolStepOutcome) → ℝ)
    (g : Fin M → PoolLevel) :
    (∑ h, if Prod.snd ∘ h = g then w h else 0) = ∑ x, w (assembleOutcome x g) := by
  rw [← Equiv.sum_comp (outcomeEquiv M), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ g', if g' = g then w (assembleOutcome x g') else 0) = _
  simp

theorem pool_original_projection {M : ℕ} (w : (Fin M → PoolStepOutcome) → ℝ)
    (x : Fin M → Bool) :
    (∑ h, if Prod.fst ∘ h = x then w h else 0) = ∑ g, w (assembleOutcome x g) := by
  rw [← Equiv.sum_comp (outcomeEquiv M), Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro g _
  change (∑ x', if x' = x then w (assembleOutcome x' g) else 0) = _
  simp

end WindowCompare
