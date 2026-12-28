module

public import Joined.Exchange
public import Joined.LastTools.SlicePair

@[expose] public section

open Finset
open Window LastTools
open scoped BigOperators

namespace WindowCompare

private theorem smean_slice {n k : ℕ} (f : Row n → ℝ) :
    expectation (slice n k) f = smean (Finset.univ : Row n) k f := by
  rw [smean_eq]
  simp [expectation, slice, card_powersetCard]

/-- Each label in either position of a stationary exchange is uniform.
The statement averages the two label contributions together. -/
theorem mean_exchange_sum {n k : ℕ} (hk : 0 < k) (hkn : k < n) (f : Fin n → ℝ) :
    expectation (slice n k) (fun X => expectation (exchanges X) (fun xy =>
      f xy.1 + f xy.2)) = 2 * (∑ i, f i) / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hkM : k ≤ (Finset.univ : Row n).card := by simpa using hkn.le
  let T := ∑ i, f i
  have hloc (X : Row n) (hc : X.card = k) :
      expectation (exchanges X) (fun xy => f xy.1 + f xy.2) =
        (k : ℝ)⁻¹ * (∑ x ∈ X, f x) +
          ((n : ℝ) - k)⁻¹ * (T - ∑ x ∈ X, f x) := by
    have hco : (Xᶜ.card : ℝ) = (n : ℝ) - k := by
      rw [card_compl, Fintype.card_fin, hc, Nat.cast_sub hkn.le]
    have hcT : ∑ y ∈ Xᶜ, f y = T - ∑ x ∈ X, f x := by
      linarith [sum_add_sum_compl X f]
    simp only [expectation, exchanges, sum_product, card_product, Nat.cast_mul,
      sum_add_distrib, sum_const, nsmul_eq_mul, hc, hco, hcT, ← mul_sum]
    field_simp [hkR.ne', hnk.ne']
    <;> ring
  rw [smean_slice]
  have he := smean_congr
    (M := (Finset.univ : Row n)) (k := k)
    (f := fun X => expectation (exchanges X) (fun xy => f xy.1 + f xy.2))
    (g := fun X => (k : ℝ)⁻¹ * (∑ x ∈ X, f x) +
      ((n : ℝ) - k)⁻¹ * (T - ∑ x ∈ X, f x))
    (fun X _ hX => hloc X hX)
  rw [he, smean_add, smean_mul_left, smean_mul_left, smean_sub,
    smean_const hkM, smean_linear hkM f]
  simp only [card_univ, Fintype.card_fin]
  change (k : ℝ)⁻¹ * (k / (n : ℝ) * T) +
    ((n : ℝ) - k)⁻¹ * (T - k / (n : ℝ) * T) = _
  field_simp [hn.ne', hkR.ne', hnk.ne']
  <;> ring

end WindowCompare
