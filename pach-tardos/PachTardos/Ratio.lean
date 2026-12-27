module

public import PachTardos.Prefix

@[expose] public section
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ} {w : α → ℝ} {h : ℝ}

lemma S_bounds (hw : ∀ i ∈ I, 1 ≤ w i) (hh : ∀ i ∈ I, w i ≤ h)
    (hk : k ≤ I.card) : (I.card : ℝ)-k ≤ S w I k ∧ S w I k ≤ (I.card-k)*h := by
  rw [S,le_div_iff₀ (total_pos hw hk),div_le_iff₀ (total_pos hw hk),← count,
    mul_comm _ (total w I k),mul_comm _ (total w I k)]
  have ho (T) (ht : T ∈ I.powersetCard k) :
      I.card-(k:ℝ) ≤ outside w I T ∧ outside w I T ≤ (I.card-(k:ℝ))*h := by
    have hs := mem_powersetCard.mp ht
    have he : I.card-(k:ℝ) = ((I \ T).card : ℝ) := by
      rw [card_sdiff_of_subset hs.1,hs.2,Nat.cast_sub hk]
    rw [he]
    have hn (j) (hj : j ∈ I \ T) := (mem_sdiff.mp hj).1
    constructor
    · simpa [outside] using (sum_le_sum (s := I \ T) (fun j hj => hw j (hn j hj)))
    · simpa [outside] using (sum_le_sum (s := I \ T) (fun j hj => hh j (hn j hj)))
  unfold total
  rw [sum_mul,sum_mul]
  exact ⟨sum_le_sum fun T ht => mul_le_mul_of_nonneg_left (ho T ht).1
    (wt_pos hw (mem_powersetCard.mp ht).1).le,
    sum_le_sum fun T ht => mul_le_mul_of_nonneg_left (ho T ht).2
      (wt_pos hw (mem_powersetCard.mp ht).1).le⟩

lemma rank_gt (hw : ∀ i ∈ I, 1 ≤ w i) (hh : ∀ i ∈ I, w i ≤ h)
    (hk : 2*k+2 ≤ I.card) : total w I k < total w I (k+1) := by
  have hl := (S_bounds hw hh (show k ≤ I.card by omega)).1
  have h1 : ((k+1 : ℕ) : ℝ) < S w I k := by
    have : (2:ℝ)*k+2 ≤ I.card := by exact_mod_cast hk
    push_cast
    linarith
  rw [S,lt_div_iff₀ (total_pos hw (by omega))] at h1
  exact lt_of_mul_lt_mul_left h1 (by positivity)

def layerRatio (w : α → ℝ) (I : Finset α) (k : ℕ) := total w I (k+1) / total w I k

omit [DecidableEq α] in
lemma S_ratio (w : α → ℝ) (I : Finset α) (k : ℕ) :
    S w I k = ((k:ℝ)+1) * layerRatio w I k := by simp [layerRatio,S,mul_div_assoc]

lemma ratio_bounds (hw : ∀ i ∈ I, 1 ≤ w i) (hh : ∀ i ∈ I, w i ≤ h)
    (hk : 2*k+2 ≤ I.card) :
    1 < layerRatio w I k ∧ ((k:ℝ)+2) * layerRatio w I (k+1) ≤ ((k:ℝ)+1) * layerRatio w I k - 1 := by
  have hd := (drops hw hh (show k < I.card by omega)).1
  rw [S_ratio,S_ratio] at hd
  push_cast at hd
  exact ⟨(one_lt_div (total_pos hw (by omega))).mpr (rank_gt hw hh hk), by linarith⟩

def prior (w : α → ℝ) (I : Finset α) : ℕ → ℝ
  | 0 => 0
  | k+1 => total w I k

lemma back_drop (hw : ∀ i ∈ I, 1 ≤ w i) (hh : ∀ i ∈ I, w i ≤ h) (h1 : 1 ≤ h)
    (hk : 2*k+2 ≤ I.card) :
    ((k:ℝ)+2) * (1 - layerRatio w I k * (prior w I k / total w I k)) ≤ 1+h := by
  cases k with
  | zero => simp [prior]; linarith
  | succ k =>
    have ht := (ratio_bounds hw hh (show 2*k+2 ≤ I.card by omega)).1
    have hl := (ratio_bounds hw hh hk).1
    have hd := (drops hw hh (show k < I.card by omega)).2
    rw [S_ratio,S_ratio] at hd
    have he : prior w I (k+1) / total w I (k+1) = (layerRatio w I k)⁻¹ := by
      simp [prior,layerRatio]
    rw [he,← div_eq_mul_inv,← div_self (show layerRatio w I k ≠ 0 by linarith),← sub_div]
    push_cast at *
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht.le)]
end PT.Rank
