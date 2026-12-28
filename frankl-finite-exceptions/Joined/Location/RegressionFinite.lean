module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

/-- The regression coefficient used in §§19.6–19.8. -/
noncomputable def regressionCoeff (M : Finset α) (k : ℕ)
    (g : Finset α → ℝ) (x : α) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    (smean M k (fun X => if x ∈ X then g X else 0) / ((k : ℝ) / M.card) -
      smean M k g)

theorem regression_pairing (M : Finset α) (k : ℕ) (hk : 0 < k) (hM : k < M.card)
    (g : Finset α → ℝ) (w : α → ℝ) :
    let p : ℝ := (k : ℝ) / M.card
    Real.sqrt (2 * Real.pi) *
      (smean M k (fun X => g X * ∑ i ∈ X, w i) - smean M k g * (p * ∑ i ∈ M, w i)) =
      p * ∑ i ∈ M, regressionCoeff M k g i * w i := by
  let p : ℝ := (k : ℝ) / M.card
  have hp : p ≠ 0 := (div_pos (by exact_mod_cast hk)
    (by exact_mod_cast (show 0 < M.card by omega))).ne'
  have hpoint : ∀ X ⊆ M, X.card = k →
      g X * ∑ i ∈ X, w i = ∑ i ∈ M, (if i ∈ X then g X else 0) * w i := by
    intro X hX _
    rw [mul_sum]
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    have h : M.filter (· ∈ X) = X := by
      ext i
      exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨hX hi, hi⟩⟩
    rw [h]
  change Real.sqrt (2 * Real.pi) * (_ - smean M k g * (p * ∑ i ∈ M, w i)) =
    p * ∑ i ∈ M, regressionCoeff M k g i * w i
  rw [smean_congr hpoint, smean_sum, mul_left_comm (smean M k g), mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  have hmul : smean M k (fun X => (if i ∈ X then g X else 0) * w i) =
      (smean M k (fun X => if i ∈ X then g X else 0)) * w i := by
    simp_rw [mul_comm _ (w i)]
    exact smean_mul_left k (w i) _
  rw [hmul]
  unfold regressionCoeff
  change _ = p * (Real.sqrt (2 * Real.pi) * (_ / p - _) * w i)
  field_simp

private theorem card_filter_absent (M : Finset α) (k : ℕ) (i : α) :
    (M.powersetCard k).filter (i ∉ ·) = (M.erase i).powersetCard k := by
  ext X
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hX, hk⟩, hi⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨fun e => hi (e ▸ hx), hX hx⟩, hk⟩
  · rintro ⟨hX, hk⟩
    exact ⟨⟨hX.trans (erase_subset _ _), hk⟩, fun hi => (mem_erase.mp (hX hi)).1 rfl⟩

/-- The expectation after fixing one label to be absent, in §19.7(a). -/
theorem single_absence_gain (M : Finset α) (k : ℕ) (hk : 0 < k) (hM : k < M.card)
    (g : Finset α → ℝ) {i : α} (hi : i ∈ M) :
    let p : ℝ := (k : ℝ) / M.card
    Real.sqrt (2 * Real.pi) * (smean (M.erase i) k g - smean M k g) =
      -(p / (1-p)) * regressionCoeff M k g i := by
  let p : ℝ := (k : ℝ) / M.card
  have hcard : 0 < (M.card : ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  have hp : 0 < p := div_pos (by exact_mod_cast hk) hcard
  have hp₁ : p < 1 := (div_lt_one hcard).mpr (by exact_mod_cast hM)
  have hq : (1 - p) ≠ 0 := (sub_pos.mpr hp₁).ne'
  have absent (f : Finset α → ℝ) :
      smean M k (fun X => if i ∉ X then f X else 0) =
        ((M.erase i).card.choose k : ℝ) / (M.card.choose k : ℝ) * smean (M.erase i) k f := by
    have hchoose : (0 : ℝ) < (M.erase i).card.choose k := by
      exact_mod_cast Nat.choose_pos (by rw [card_erase_of_mem hi]; omega)
    rw [smean_eq, smean_eq, ← sum_filter, card_filter_absent]
    field_simp
  have hprob := absent (fun _ => 1)
  have hrest : smean M k (fun X => if i ∉ X then (1:ℝ) else 0) =
      1 - smean M k (fun X => if i ∈ X then (1:ℝ) else 0) := by
    calc
      _ = smean M k (fun X => (1:ℝ) - if i ∈ X then 1 else 0) :=
        smean_congr fun X _ _ => by by_cases h : i ∈ X <;> simp [h]
      _ = _ := by rw [smean_sub, smean_const hM.le]
  rw [hrest, smean_mem hM.le hi, smean_const (by rw [card_erase_of_mem hi]; omega), mul_one] at hprob
  change 1 - p = _ at hprob
  have hsum : smean M k (fun X => if i ∈ X then g X else 0) +
      smean M k (fun X => if i ∉ X then g X else 0) = smean M k g := by
    rw [← smean_add]
    exact smean_congr fun X _ _ => by by_cases h : i ∈ X <;> simp [h]
  rw [absent, ← hprob] at hsum
  change Real.sqrt (2 * Real.pi) * (_ - _) = -(p / (1-p)) * regressionCoeff M k g i
  unfold regressionCoeff
  change _ = -(p / (1-p)) * (Real.sqrt (2 * Real.pi) * (_ / p - _))
  set a := smean (M.erase i) k g
  set b := smean M k g
  set c := smean M k (fun X => if i ∈ X then g X else 0)
  clear_value p
  rw [show c = b - (1-p)*a by linarith only [hsum]]
  field_simp
  ring

/-- Averaging the single-label operation on an arbitrary nonempty set of labels. -/
theorem average_absence_gain (M I : Finset α) (k : ℕ) (hk : 0 < k) (hM : k < M.card)
    (g : Finset α → ℝ) (hI : I ⊆ M) (hIn : I.Nonempty) :
    let p : ℝ := (k : ℝ) / M.card
    Real.sqrt (2 * Real.pi) *
      ((∑ i ∈ I, smean (M.erase i) k g) / I.card - smean M k g) =
      -(p / (1-p)) * ((∑ i ∈ I, regressionCoeff M k g i) / I.card) := by
  let p : ℝ := (k : ℝ) / M.card
  let C := Real.sqrt (2 * Real.pi)
  have hcard : (I.card : ℝ) ≠ 0 := by exact_mod_cast hIn.card_ne_zero
  change C * (_ / (I.card : ℝ) - _) = -(p / (1-p)) * (_ / (I.card : ℝ))
  rw [div_sub' hcard, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum, mul_sum]
  exact sum_congr rfl fun i hi => single_absence_gain M k hk hM g (hI hi)


/-- The regression score is centered whenever the slice has positive size. -/
theorem regression_coeff_centered (M : Finset α) (k : ℕ) (hk : 0 < k) (hM : k < M.card)
    (g : Finset α → ℝ) : ∑ x ∈ M, regressionCoeff M k g x = 0 := by
  let p : ℝ := (k : ℝ) / M.card
  have hp : 0 < p := div_pos (by exact_mod_cast hk)
    (by exact_mod_cast (show 0 < M.card by omega))
  have hcard : (M.card : ℝ) ≠ 0 := by exact_mod_cast (show M.card ≠ 0 by omega)
  have h := regression_pairing M k hk hM g (fun _ => 1)
  change Real.sqrt (2*Real.pi) * (_ - smean M k g * (p * ∑ x ∈ M, (1:ℝ))) =
    p * ∑ x ∈ M, regressionCoeff M k g x * 1 at h
  have hcount : p * (∑ x ∈ M, (1:ℝ)) = k := by
    dsimp [p]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    field_simp
  have hrow : smean M k (fun X => g X * ∑ x ∈ X, (1:ℝ)) =
      (k : ℝ) * smean M k g := by
    rw [← smean_mul_left]
    refine smean_congr fun X _ hX => ?_
    rw [sum_const,nsmul_eq_mul,mul_one,hX,mul_comm]
  rw [hcount,hrow,mul_comm (smean M k g),sub_self,mul_zero] at h
  simp only [mul_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hp.ne'

theorem smean_map_permutation (M : Finset α) (k : ℕ) (π : Equiv.Perm α)
    (hπ : M.map π.toEmbedding = M) (g : Finset α → ℝ) :
    smean M k (fun X => g (X.map π.toEmbedding)) = smean M k g := by
  have back (X : Finset α) : (X.map π.toEmbedding).map π.symm.toEmbedding = X := by
    rw [map_map, show π.toEmbedding.trans π.symm.toEmbedding = Function.Embedding.refl α by ext z; simp]
    exact map_refl
  have forth (X : Finset α) : (X.map π.symm.toEmbedding).map π.toEmbedding = X := by
    rw [map_map, show π.symm.toEmbedding.trans π.toEmbedding = Function.Embedding.refl α by ext z; simp]
    exact map_refl
  rw [smean_eq, smean_eq]
  congr 1
  apply sum_nbij' (fun X => X.map π.toEmbedding) (fun X => X.map π.symm.toEmbedding)
  · intro X hX
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨hπ ▸ map_subset_map.mpr h₁,by simpa using h₂⟩
  · have hback : M.map π.symm.toEmbedding = M := by
      exact (congrArg (map π.symm.toEmbedding) hπ).symm.trans (back M)
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨hback ▸ map_subset_map.mpr h₁,by simpa using h₂⟩
  · intro X _
    exact back X
  · intro X _
    exact forth X
  · intro X _
    rfl

/-- Regression commutes with relabeling of the population. This applies
in particular to each within-cell permutation in §19.3. -/
theorem regression_coeff_permutation (M : Finset α) (k : ℕ) (π : Equiv.Perm α)
    (hπ : M.map π.toEmbedding = M) (g : Finset α → ℝ) (i : α) :
    regressionCoeff M k (fun X => g (X.map π.toEmbedding)) i =
      regressionCoeff M k g (π i) := by
  have hmem (X : Finset α) : π i ∈ X.map π.toEmbedding ↔ i ∈ X := by simp
  unfold regressionCoeff
  rw [smean_map_permutation M k π hπ g]
  have eqMean : smean M k (fun X => if i ∈ X then g (X.map π.toEmbedding) else 0) =
      smean M k (fun X => if π i ∈ X then g X else 0) := calc
    _ = smean M k (fun X => if π i ∈ X.map π.toEmbedding then g (X.map π.toEmbedding) else 0) := by
      simp_rw [hmem]
    _ = _ := smean_map_permutation M k π hπ (fun X => if π i ∈ X then g X else 0)
  rw [eqMean]

end Location
