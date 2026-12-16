module
public import FK.MixedScalar
public import FK.Scalar

@[expose] public section

/-! The counting argument of EMC.MarkedCount with the exact stable density. -/
namespace FK.Mixed
open Finset UniformEMC EMC EMC.Marked

variable {n k : ℕ} {i j : Fin n} {F : Finset (Finset (Fin n))}

lemma outside_gap (hn : n = 3*k+1) (hk : 3 ≤ k) (hs : ∀ X ∈ F, X.card = k)
    (hcard : F.card = hmSize n k + 1) (hij : i ≠ j) :
    avg (layer (k-1) (ground i j)) (R F i j) ≤ avg (layer k (ground i j)) (ind F) + (((2*k-1).choose (k-1) : ℝ)-2)/((3*k-1).choose k : ℝ) := by
  have hratio : (n-2).choose k = 2 * (n-2).choose (k-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
    have h := Nat.choose_succ_right_eq (n-2) (k-1)
    rw [Nat.sub_add_cancel (by omega), show n-2-(k-1) = 2*k by omega] at h
    rw [h]
    ring
  have h := card_bookkeeping (by omega : 1 ≤ k) hs hij
  unfold hmSize at hcard
  rw [show n-2-k = 2*k-1 by omega] at hcard
  have hsum : (missing F k i j).card + (missing F k j i).card + 2 ≤ (dPart F i j).card + (2*k-1).choose (k-1) := by omega
  have hj' : (∑ X ∈ layer (k-1) (ground i j), miss F j X) = (missing F k j i).card := by
    rw [ground, pair_comm]
    exact sum_miss F k j i
  rw [mean_R, avg, avg, avg, sum_miss, hj', sum_outside hs,
    layer, layer, card_powersetCard, card_powersetCard, ground_card hij, show 3*k-1 = n-2 by omega, hratio,
    Nat.cast_mul, Nat.cast_ofNat, ← add_div, ← div_mul_eq_div_div, mul_comm (2:ℝ)]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h' : ((missing F k i j).card : ℝ) + (missing F k j i).card + 2 ≤
      (dPart F i j).card + ((2*k-1).choose (k-1) : ℝ) := by exact_mod_cast hsum
  linarith only [h']

private lemma cap_identity (hn : n = 3*k+1) (hk : 3 ≤ k) :
    (k:ℝ) / n - (k:ℝ) / n * density k =
      kap n k * (coordCap k) := by
  have : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [hn, coordCap, kap]
  push_cast
  rw [add_sub_cancel_right]
  rw [show 3*(k:ℝ)+1-k=2*k+1 by ring]
  field_simp

lemma coord_cap (hn : n = 3*k+1) (hk : 3 ≤ k) (hij : i ≠ j)
    (havg : avg (layer k univ) (ind F) = density k) :
    coeff k (ind F) i ≤ coordCap k - avg (layer (k-1) (ground i j)) (miss F i) := by
  have hk₀ : 0 < k := by omega
  have hn₀ : k < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h₀ : avg (layer k univ) (fun X => if i ∈ X ∧ j ∉ X then 1 - ind F X else 0)
      ≤ avg (layer k univ) (fun X => (if i ∈ X then 1 else 0) -
        ind F X * (if i ∈ X then 1 else 0)) := by
    apply avg_mono
    intro X hX
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> by_cases h : X ∈ F <;> simp [hi, hj, ind, h]
  have hmark : avg (layer k univ) (fun X => if i ∈ X ∧ j ∉ X then 1 - ind F X else 0)
      = kap (Fintype.card (Fin n)) k * avg (layer (k-1) (ground i j)) (miss F i) := by
    have hc : ((layer (k-1) (ground i j)).card : ℝ) ≠ 0 := by
      rw [layer, card_powersetCard, ground_card hij]
      exact_mod_cast Nat.choose_ne_zero (show k-1 ≤ n-2 by omega)
    rw [avg, sum_one_mark hk₀ (fun X => 1 - ind F X) hij, avg, ← one_mark_card_ratio hk₀ hn₀ hij]
    change _ = (↑(layer (k-1) (ground i j)).card : ℝ) / _ * _
    rw [div_mul_div_comm, mul_comm (↑(layer k (univ : Finset (Fin n))).card : ℝ),
      mul_div_mul_left _ _ hc]
    rfl
  rw [hmark, avg_sub, avg_coord hn₀.le, avg_mul_coord hk₀ hn₀, havg, Fintype.card_fin] at h₀
  have hp := kap_pos_nat hk₀ hn₀
  rw [Fintype.card_fin] at hp
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₀, cap_identity hn hk]

end FK.Mixed
