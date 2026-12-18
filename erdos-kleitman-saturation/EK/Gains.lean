module
public import EK.Rates
@[expose] public section

open Finset
namespace EK.SliceProof
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {P : Blocks V r}
  {i j k : Fin r} {K D : Finset (Fin r)}

/-- Rule priority ensures that the uncapped coordinate never pays a loss. -/
noncomputable def rules (P : Blocks V r) (j : Fin r) (K T D : Finset (Fin r)) (i : Fin r) : Rule :=
  if i = j then plain else if i ∈ D then unlucky (P.B i) else if i ∈ T then very (P.B i).card
  else if i ∈ K then marked (P.B i).card else normal (P.B i).card

noncomputable def gain (P : Blocks V r) (j : Fin r) (K T D : Finset (Fin r)) :=
  ∏ i, (rules P j K T D i).gain

theorem gain_one (P : Blocks V r) (j : Fin r) (K T D : Finset (Fin r)) (i : Fin r) :
    1 ≤ (rules P j K T D i).gain := by
  unfold rules
  split
  · exact le_rfl
  split
  · exact (by decide : 1 ≤ 64)
  split
  · exact Nat.pow_pos (by decide : 0 < 2)
  split
  · exact Nat.pow_pos (by decide : 0 < 2)
  exact le_rfl

theorem gain_sub (P : Blocks V r) (j : Fin r) (K T D A : Finset (Fin r)) :
    (∏ i ∈ A, (rules P j K T D i).gain) ≤ gain P j K T D :=
  prod_le_prod_of_subset_of_one_le' (subset_univ A) fun i _ _ => gain_one P j K T D i

theorem gain_single (P : Blocks V r) (j : Fin r) (K T D : Finset (Fin r)) (i : Fin r) :
    (rules P j K T D i).gain ≤ gain P j K T D :=
  single_le_prod' (fun i _ => gain_one P j K T D i) (mem_univ i)

theorem gain_a (_hr : 10000000 ≤ r) (hl : Large P r) (hi : i ≠ j) :
    2^(r/30) ≤ gain P j {i} ∅ ∅ := by
  apply le_trans _ (gain_single P j {i} ∅ ∅ i)
  simp only [rules,if_neg hi,notMem_empty,↓reduceIte,mem_singleton,marked]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (hl i))

theorem gain_b (_hr : 10000000 ≤ r) (hl : Large P r)
    (hk : K.card = 60) (hj : j ∉ K) :
    2^(60*(r/30)) ≤ gain P j K ∅ ∅ := by
  have h (i : Fin r) (hi : i ∈ K) : 2^(r/30) ≤ (rules P j K ∅ ∅ i).gain := by
    have hij : i ≠ j := by rintro rfl; contradiction
    simp only [rules,if_neg hij,notMem_empty,↓reduceIte,hi,marked]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (hl i))
  have ht := (prod_le_prod' h).trans (gain_sub P j K ∅ ∅ K)
  rwa [prod_const,hk,← pow_mul,Nat.mul_comm (r/30)] at ht

theorem gain_c (_hr : 10000000 ≤ r) (hl : Large P r) (hi : i ≠ j) :
    2^(999*r/1000) ≤ gain P j ∅ {i} ∅ := by
  apply le_trans _ (gain_single P j ∅ {i} ∅ i)
  simp only [rules,if_neg hi,notMem_empty,↓reduceIte,mem_singleton,very]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left _ (hl i)))

theorem gain_d (hr : 10000000 ≤ r) (hl : Large P r) (hi : i ≠ j) (hk : k ≠ j)
    (he : i ≠ k ∨ 11*r ≤ 10*(P.B i).card) :
    2^(101*r/100) ≤ gain P j {k} {i} ∅ := by
  rcases he with h|h
  · have g := gain_sub P j {k} {i} ∅ {i,k}
    rw [prod_insert (by simpa using h),prod_singleton] at g
    simp only [rules,if_neg hi,if_neg hk,notMem_empty,↓reduceIte,mem_singleton,Ne.symm h,
      very,marked,← pow_add] at g
    apply le_trans _ g
    exact Nat.pow_le_pow_right (by decide) (by have := hl i; have := hl k; omega)
  apply le_trans _ (gain_single P j {k} {i} ∅ i)
  simp only [rules,if_neg hi,notMem_empty,↓reduceIte,mem_singleton,very]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem gain_e (_hr : 10000000 ≤ r) (hl : Large P r) (hi : i ≠ j)
    (hd : r ≤ 3*D.card) (hj : j ∉ D) (ht : i ∉ D) :
    2^(25*r/10) ≤ gain P j ∅ {i} D := by
  have g := gain_sub P j ∅ {i} D (insert i D)
  rw [prod_insert ht] at g
  have h : (∏ k ∈ D, (rules P j ∅ {i} D k).gain) = (2^6)^D.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro k hk
    have hkj : k ≠ j := by rintro rfl; contradiction
    simp only [rules,if_neg hkj,if_pos hk,unlucky]
    rfl
  rw [h,← pow_mul] at g
  simp only [rules,if_neg hi,if_neg ht,mem_singleton,↓reduceIte,very,← pow_add] at g
  apply le_trans _ g
  exact Nat.pow_le_pow_right (by decide) (by have := hl i; omega)


end EK.SliceProof
