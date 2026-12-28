module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Joined.EntropySampling

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

private theorem sum_uniform_event {α : Type*} [DecidableEq α] {S E : Finset α}
    (hE : E ⊆ S) (hne : E.Nonempty) :
    IsFiniteLaw S (fun x => if x ∈ E then (E.card : ℝ)⁻¹ else 0) := by
  refine ⟨fun x _ => by dsimp only; split_ifs <;> positivity, ?_⟩
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hne.card_ne_zero)

theorem cost_uniform_event {α : Type*} [DecidableEq α] {S E : Finset α}
    (hE : E ⊆ S) (hne : E.Nonempty) :
    cost S (fun x => if x ∈ E then (E.card : ℝ)⁻¹ else 0) =
      -Real.log ((E.card : ℝ) / S.card) := by
  have hE₀ : 0 < (E.card : ℝ) := by exact_mod_cast hne.card_pos
  have hS₀ : 0 < (S.card : ℝ) := by exact_mod_cast (hne.mono hE).card_pos
  unfold cost
  simp only [apply_ite (fun z : ℝ => z * Real.log (z * S.card)), zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hE₀.ne', one_mul, ← div_eq_inv_mul,
    Real.log_div hS₀.ne' hE₀.ne', Real.log_div hE₀.ne' hS₀.ne']
  ring

/-- A finite event with probability `r` contributes at least
`r log(1/β) - log 2` to the relative entropy against the uniform law. -/
theorem cost_event_lower_bound {α : Type*} [DecidableEq α] (S B : Finset α)
    (hB : B ⊆ S) (hB₀ : B.Nonempty) (hB₁ : B ≠ S) (p : α → ℝ)
    (hp : IsFiniteLaw S p) :
    (∑ x ∈ B, p x) * (-Real.log ((B.card : ℝ) / S.card)) - Real.log 2 ≤ cost S p := by
  let q (_ : α) := (S.card : ℝ)⁻¹
  let r := ∑ x ∈ B, p x
  let C := S \ B
  let β := (B.card : ℝ) / S.card
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast (hB₀.mono hB).card_pos
  have hb : 0 < β := by dsimp [β]; exact div_pos (by exact_mod_cast hB₀.card_pos) hs
  have hβ₁ : β < 1 := by
    apply (div_lt_one hs).mpr
    exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB, hB₁⟩)
  have hr : 0 ≤ r := sum_nonneg fun x hx => hp.1 x (hB hx)
  have hcsub : C ⊆ S := sdiff_subset
  have hpc : ∑ x ∈ C, p x = 1 - r := by
    have h := sum_sdiff (f := p) hB
    change (∑ x ∈ C, p x) + r = ∑ x ∈ S, p x at h
    linarith [hp.2]
  have hqB : ∑ x ∈ B, q x = β := by simp [q, β, nsmul_eq_mul, div_eq_mul_inv]
  have hqC : ∑ x ∈ C, q x = 1 - β := by
    have h := sum_sdiff (f := q) hB
    have ht : ∑ x ∈ S, q x = 1 := by simp [q, nsmul_eq_mul, hs.ne']
    change (∑ x ∈ C, q x) + (∑ x ∈ B, q x) = ∑ x ∈ S, q x at h
    rw [hqB, ht] at h
    linarith
  have h₁ := entropy_log_sum B p q (fun x hx => hp.1 x (hB hx))
    (fun _ _ => inv_nonneg.mpr hs.le) (fun _ _ _ => inv_pos.mpr hs)
  have h₂ := entropy_log_sum C p q (fun x hx => hp.1 x (hcsub hx))
    (fun _ _ => inv_nonneg.mpr hs.le) (fun _ _ _ => inv_pos.mpr hs)
  have hsum : relativeEntropy B p q + relativeEntropy C p q = cost S p := by
    have h := sum_sdiff (f := fun x => p x * Real.log (p x / q x)) hB
    unfold relativeEntropy cost
    rw [add_comm, h]
    simp [q, div_inv_eq_mul]
  rw [hqB] at h₁
  change r * Real.log (r / β) ≤ _ at h₁
  rw [hpc, hqC] at h₂
  have hrep (a b : ℝ) (hb : 0 < b) :
      a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.log_div ha hb.ne']; ring
  rw [hrep r β hb] at h₁
  change (1-r) * Real.log ((1-r) / (1-β)) ≤ _ at h₂
  rw [hrep (1-r) (1-β) (by linarith)] at h₂
  have hr₁ : 0 ≤ 1-r := by rw [← hpc]; exact sum_nonneg fun x hx => hp.1 x (hcsub hx)
  have hlog : Real.log (1-β) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hbin := Real.binEntropy_le_log_two (p := r)
  rw [Real.binEntropy, Real.log_inv, Real.log_inv] at hbin
  change r * (-Real.log β) - Real.log 2 ≤ _
  nlinarith only [h₁, h₂, hsum, hbin, mul_nonpos_of_nonneg_of_nonpos hr₁ hlog]

theorem restrict_law_mass (n k b : ℕ) (hb : b ≤ k)
    (p : Row n → ℝ) (hp : IsFiniteLaw (slice n k) p) :
    IsFiniteLaw (slice n b) (restrictLaw (k := k) (b := b) p) := by
  classical
  have hq : (k.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  refine ⟨fun Y _ => sum_nonneg fun X hX => ?_, ?_⟩
  · split_ifs
    · exact div_nonneg (hp.1 _ hX) (by positivity)
    · exact le_rfl
  unfold restrictLaw
  rw [sum_comm]
  have he (X : Row n) (hX : X ∈ slice n k) :
      (∑ Y ∈ slice n b, if Y ⊆ X then p X / k.choose b else 0) = p X := by
    rw [← sum_filter]
    have hsets : (slice n b).filter (fun Y => Y ⊆ X) = X.powersetCard b := by
      ext Y
      simp [slice, mem_powersetCard, and_comm]
    rw [hsets, sum_const, card_powersetCard, (mem_powersetCard.mp hX).2, nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl he, hp.2]


theorem entropy_sampling_event (n k b : ℕ) (hb₀ : 0 < b) (hb : b ≤ k) (hk : k ≤ n)
    (E B : Family n) (hE : E ⊆ slice n k) (hne : E.Nonempty) (hB : B ⊆ slice n b)
    (κ : ℝ) (hκ : 0 < κ) :
    let μ := fun X : Row n => if X ∈ E then (E.card : ℝ)⁻¹ else 0
    κ ≤ ∑ Y ∈ B, restrictLaw (k := k) (b := b) μ Y →
    density (slice n k) (· ∈ E) ≤
      ((2 : ℝ) ^ κ⁻¹ * density (slice n b) (· ∈ B)) ^ (κ * k / b) := by
  classical
  intro μ hhit
  have hμ : IsFiniteLaw (slice n k) μ := sum_uniform_event hE hne
  let p := restrictLaw (k := k) (b := b) μ
  let r := ∑ x ∈ B, p x
  let t := (E.card : ℝ) / (slice n k).card
  let β := (B.card : ℝ) / (slice n b).card
  have ht₀ : 0 < t := div_pos (by exact_mod_cast hne.card_pos)
    (by exact_mod_cast (hne.mono hE).card_pos)
  have ht₁ : t ≤ 1 := (div_le_one (by exact_mod_cast (hne.mono hE).card_pos)).mpr
    (by exact_mod_cast card_le_card hE)
  have hbne : B.Nonempty := by
    by_contra! hz
    rw [hz, sum_empty] at hhit
    linarith
  have hβ₀ : 0 < β := div_pos (by exact_mod_cast hbne.card_pos)
    (by exact_mod_cast (hbne.mono hB).card_pos)
  have hβ₁ : β ≤ 1 := (div_le_one (by exact_mod_cast (hbne.mono hB).card_pos)).mpr
    (by exact_mod_cast card_le_card hB)
  have hβlog : Real.log β ≤ 0 := Real.log_nonpos hβ₀.le hβ₁
  have hd {s b : Family n} (h : b ⊆ s) :
      density s (· ∈ b) = (b.card : ℝ) / s.card := by
    rw [density, filter_mem_eq_inter, inter_eq_right.mpr h]
  rw [hd hE, hd hB]
  change t ≤ ((2 : ℝ) ^ κ⁻¹ * β) ^ (κ * k / b)
  let R := κ * (k : ℝ) / b
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos (mul_pos hκ (by exact_mod_cast (show 0 < k by omega)))
      (by exact_mod_cast hb₀)
  have hbase : 0 < (2 : ℝ)^κ⁻¹ * β := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hβ₀
  apply (Real.log_le_log_iff ht₀ (Real.rpow_pos_of_pos hbase R)).mp
  rw [Real.log_rpow hbase, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hβ₀.ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  by_cases h : B = slice n b
  · have he : β = 1 := by dsimp [β]; rw [h, div_self (by exact_mod_cast (hbne.mono hB).card_ne_zero)]
    rw [he, Real.log_one, add_zero]
    exact (by
      have ht := Real.log_nonpos ht₀.le ht₁
      exact ht.trans (mul_nonneg hR.le (mul_nonneg (inv_nonneg.mpr hκ.le) (Real.log_nonneg (by norm_num)))))
  · have hl := cost_event_lower_bound (slice n b) B hB hbne h p (restrict_law_mass n k b hb μ hμ)
    have hu := entropy_sampling_restrict n k b hb hk μ hμ
    rw [cost_uniform_event hE hne] at hu
    change cost (slice n b) p ≤ (b : ℝ) / k * (-Real.log t) at hu
    change r * (-Real.log β) - Real.log 2 ≤ cost (slice n b) p at hl
    have hκr : κ ≤ r := hhit
    have hleft := (sub_le_sub_right
      (mul_le_mul_of_nonneg_right hκr (neg_nonneg.mpr hβlog)) (Real.log 2)).trans (hl.trans hu)
    have hn : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb₀
    rw [show R * (κ⁻¹ * Real.log 2 + Real.log β) =
      ((k : ℝ) * (Real.log 2 + κ * Real.log β)) / b by dsimp [R]; field_simp]
    rw [div_mul_eq_mul_div] at hleft
    have hbound := (le_div_iff₀ hn).mp hleft
    apply (le_div_iff₀ hbR).mpr
    nlinarith only [hbound]

end WindowCompare
