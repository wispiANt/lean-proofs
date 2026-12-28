module

public import Joined.EntropySlices
public import Joined.Tree.PoolDeletion
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window WindowCompare
open scoped BigOperators

namespace WindowTree

/-- A law conditioned uniformly on a finite event. -/
noncomputable def eventLaw {α : Type*} [DecidableEq α] (E : Finset α) (x : α) : ℝ :=
  if x ∈ E then (E.card : ℝ)⁻¹ else 0

private theorem eventLaw_mass {α : Type*} [DecidableEq α] {S E : Finset α}
    (hE : E ⊆ S) (hne : E.Nonempty) : IsFiniteLaw S (eventLaw E) := by
  refine ⟨fun x _ => by unfold eventLaw; split_ifs <;> positivity, ?_⟩
  unfold eventLaw
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hne.card_ne_zero)

private theorem pair_subset_filter_eq {m n k l : ℕ} (U : RowPair m n) :
    (productSlice m n k l).filter (fun X => X.1 ⊆ U.1 ∧ X.2 ⊆ U.2) =
      U.1.powersetCard k ×ˢ U.2.powersetCard l := by
  ext ⟨X,Y⟩
  simp only [productSlice, mem_filter, mem_product, Window.slice, mem_powersetCard, subset_univ, true_and]
  tauto

/-- Restricting both parts of a finite pool law preserves its total mass. -/
theorem restrictLaw_product_mass {m n K L k l : ℕ}
    (hk : k ≤ K) (hl : l ≤ L) {p : RowPair m n → ℝ} (hp : IsFiniteLaw (productSlice m n K L) p) :
    IsFiniteLaw (productSlice m n k l) (restrictLawPair (k := K) (l := L) (b := k) (c := l) p) := by
  classical
  have hchoose : ((K.choose k : ℝ) * (L.choose l : ℝ)) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos hk).ne') (by exact_mod_cast (Nat.choose_pos hl).ne')
  refine ⟨fun Y _ => sum_nonneg fun X hX => ?_, ?_⟩
  · split_ifs
    · exact div_nonneg (hp.1 _ hX) (by positivity)
    · exact le_rfl
  unfold restrictLawPair
  rw [sum_comm]
  have h (X : RowPair m n) (hX : X ∈ productSlice m n K L) :
      (∑ Y ∈ productSlice m n k l,
        if Y.1 ⊆ X.1 ∧ Y.2 ⊆ X.2 then p X / ((K.choose k : ℝ) * L.choose l) else 0) = p X := by
    obtain ⟨h1,h2⟩ := mem_product.mp hX
    rw [← sum_filter, pair_subset_filter_eq, sum_const, nsmul_eq_mul, card_product,
      card_powersetCard, card_powersetCard, (mem_powersetCard.mp h1).2, (mem_powersetCard.mp h2).2,
      Nat.cast_mul]
    exact mul_div_cancel₀ _ hchoose
  rw [sum_congr rfl h, hp.2]

/-- Event mass of the restricted law, in conditional sampling form. -/
theorem restrictLaw_product_event {m n K L k l : ℕ}
    (E B : Finset (RowPair m n)) (hE : E ⊆ productSlice m n K L)
    (hB : B ⊆ productSlice m n k l) :
    (∑ Y ∈ B, restrictLawPair (k := K) (l := L) (b := k) (c := l) (eventLaw E) Y) =
      𝔼 U ∈ E, density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ B) := by
  classical
  unfold restrictLawPair
  rw [sum_comm, expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  have he : ∀ U ∈ productSlice m n K L,
      (∑ Y ∈ B, if Y.1 ⊆ U.1 ∧ Y.2 ⊆ U.2 then eventLaw E U / ((K.choose k : ℝ) * L.choose l) else 0) =
      if U ∈ E then (E.card : ℝ)⁻¹ * density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ B)
      else 0 := by
    intro U hU
    obtain ⟨h1,h2⟩ := mem_product.mp hU
    by_cases hu : U ∈ E
    · have hsets :
          B.filter (fun Y => Y.1 ⊆ U.1 ∧ Y.2 ⊆ U.2) =
            (U.1.powersetCard k ×ˢ U.2.powersetCard l).filter (· ∈ B) := by
        ext Y
        rw [← pair_subset_filter_eq]
        simp only [mem_filter]
        exact ⟨fun h => ⟨⟨hB h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
      rw [← sum_filter, hsets, sum_const, nsmul_eq_mul, ite_eq_left hu, density, card_product,
        card_powersetCard, card_powersetCard, (mem_powersetCard.mp h1).2, (mem_powersetCard.mp h2).2,
        Nat.cast_mul]
      simp only [eventLaw, hu, ite_true, div_eq_mul_inv]
      ring
    · simp [eventLaw, hu]
  rw [sum_congr rfl he, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE]

/-- Exponential density estimate for a two-part pool event whose conditional
probability of a rejected row is at least κ. This is the product event
version of §2.14(c) used in §25.1. -/
theorem pool_event_entropy {m n k l b : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hb : 0 < b)
    (hm : b*k ≤ m) (hn : b*l ≤ n)
    (E B : Finset (RowPair m n)) (hE : E ⊆ productSlice m n (b*k) (b*l))
    (hB : B ⊆ productSlice m n k l) (κ : ℝ) (hκ : 0 < κ)
    (hhit : ∀ U ∈ E, κ ≤ density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ B))
    (hsmall : (density (productSlice m n k l) (· ∈ B))^(κ / 2) ≤ 1 / 2) :
    density (productSlice m n (b*k) (b*l)) (· ∈ E) ≤
      (density (productSlice m n k l) (· ∈ B))^(κ * b / 2) := by
  classical
  let S := productSlice m n (b*k) (b*l)
  let T := productSlice m n k l
  let p := density S (· ∈ E)
  let δ := density T (· ∈ B)
  have hδ₀ : 0 ≤ δ := by unfold δ density; positivity
  by_cases he : E.Nonempty
  · have hk' : k ≤ b*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ b by omega)
    have hl' : l ≤ b*l := by simpa using Nat.mul_le_mul_right l (show 1 ≤ b by omega)
    let μ := eventLaw E
    let ν := restrictLawPair (k := b*k) (l := b*l) (b := k) (c := l) μ
    have hμ := eventLaw_mass hE he
    have hν := restrictLaw_product_mass hk' hl' hμ
    have hhit' : κ ≤ ∑ Y ∈ B, ν Y := by
      rw [restrictLaw_product_event E B hE hB, ← expect_const he κ]
      exact expect_le_expect hhit
    have hne : B.Nonempty := by
      by_contra! h
      rw [h, sum_empty] at hhit'
      linarith
    have hden {S F : Finset (RowPair m n)} (hFS : F ⊆ S) :
        density S (· ∈ F) = (F.card : ℝ) / S.card := by
      rw [density, filter_mem_eq_inter, inter_eq_right.mpr hFS]
    have hp : 0 < p := by
      change 0 < density S (· ∈ E)
      rw [hden hE]
      exact div_pos (by exact_mod_cast he.card_pos) (by exact_mod_cast (he.mono hE).card_pos)
    have hδ : 0 < δ := by
      change 0 < density T (· ∈ B)
      rw [hden hB]
      exact div_pos (by exact_mod_cast hne.card_pos) (by exact_mod_cast (hne.mono hB).card_pos)
    have hδ₁ : δ ≤ 1 := by
      change density T (· ∈ B) ≤ 1
      rw [hden hB, div_le_one (by exact_mod_cast (hne.mono hB).card_pos)]
      exact_mod_cast card_le_card hB
    have hproper : B ≠ T := by
      intro h
      have heq : δ = 1 := by
        change density T (· ∈ B) = 1
        rw [hden hB, h, div_self (by exact_mod_cast (hne.mono hB).card_ne_zero)]
      change δ ^ (κ / 2) ≤ 1 / 2 at hsmall
      rw [heq, Real.one_rpow] at hsmall
      norm_num at hsmall
    have hlower := cost_event_lower_bound T B hB hne hproper ν hν
    rw [← hden hB] at hlower
    have hUpper := entropy_sampling_restrict_pair m n (b*k) (b*l) k l hk' hm hl' hn μ hμ
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    have hratio : max ((k : ℝ) / (b*k : ℕ)) ((l : ℝ) / (b*l : ℕ)) = 1 / (b : ℝ) := by
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      rw [Nat.cast_mul, Nat.cast_mul, show (k : ℝ) / ((b : ℝ) * k) = 1 / (b : ℝ) by field_simp,
        show (l : ℝ) / ((b : ℝ) * l) = 1 / (b : ℝ) by field_simp, max_self]
    change cost T ν ≤ _ * cost S (fun X => if X ∈ E then (E.card : ℝ)⁻¹ else 0) at hUpper
    rw [hratio, cost_uniform_event hE he, ← hden hE, one_div_mul_eq_div] at hUpper
    have hcomp := (sub_le_sub_right (mul_le_mul_of_nonneg_right hhit'
      (neg_nonneg.mpr (Real.log_nonpos hδ.le hδ₁))) (Real.log 2)).trans
        (hlower.trans hUpper)
    have hsmalllog : Real.log 2 ≤ κ / 2 * (-Real.log δ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hδ _) hsmall
      change Real.log (δ ^ (κ / 2)) ≤ Real.log (1 / 2) at h
      rw [Real.log_rpow hδ, one_div, Real.log_inv] at h
      linarith
    exact badPool_entropy_exponent p δ κ b hp hδ (by exact_mod_cast hb) hsmalllog hcomp
  · have hz : p = 0 := by
      simp [p, density, Finset.not_nonempty_iff_eq_empty.mp he]
    change p ≤ δ^(κ * b / 2)
    rw [hz]
    exact Real.rpow_nonneg hδ₀ _

end WindowTree
