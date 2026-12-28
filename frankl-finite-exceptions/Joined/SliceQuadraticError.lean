module

public import Joined.ExchangeAverages
public import Joined.SharpExchange

@[expose] public section

open Finset
open Window LastTools
open scoped BigOperators

namespace WindowCompare

private theorem mean_distrib {α : Type*} (S : Finset α) (F G : α → ℝ) (a b : ℝ) :
    expectation S (fun x => a * F x + b * G x) =
      a * expectation S F + b * expectation S G := by
  simp only [expectation, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

private theorem mean_mono {α : Type*} (S : Finset α) {F G : α → ℝ}
    (h : ∀ x ∈ S, F x ≤ G x) : expectation S F ≤ expectation S G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem mean_abs {α : Type*} (S : Finset α) (F : α → ℝ) :
    |expectation S F| ≤ expectation S (fun x => |F x|) := by
  unfold expectation
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

private theorem mean_scale {α : Type*} (S : Finset α) (F : α → ℝ) (a : ℝ) :
    expectation S (fun x => a * F x) = a * expectation S F := by
  simp only [expectation, ← mul_sum, mul_div_assoc]

/-- The signed quadratic variation bound used in the smooth interpolation.
All factors are uniform in the sampling fraction. -/
theorem slice_quadratic_error {n k : ℕ} (hk : 0 < k) (hk₂ : 2*k ≤ n)
    (b : Fin n → ℝ) (hb : Centered b) (f : ℝ → ℝ)
    (hf₀ : ∀ x, |f x| ≤ 1) (hf₁ : ∀ x y, |f x - f y| ≤ |x-y|) :
    let M : Row n := Finset.univ
    let σsq := sliceVariance k (score b)
    let B := (k : ℝ) / n * ∑ i, |b i|^3
    |expectation (slice n k) (fun X => (sV M k b X - σsq) * f (score b X))| ≤
      2 * B + 2 * σsq / n := by
  have hkn : k < n := by omega
  let M : Row n := Finset.univ
  let p := (k : ℝ) / n
  let κ := (n : ℝ) / (k * ((n : ℝ) - k))
  let σsq := sliceVariance k (score b)
  let Q i := b i ^ 2 - (∑ j, b j ^ 2) / (n : ℝ)
  let B := p * ∑ i, |b i|^3
  change |expectation (slice n k) (fun X => (sV M k b X - σsq) * f (score b X))| ≤
    2 * B + 2 * σsq / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hκ : 0 < κ := div_pos hn (mul_pos hkR hnk)
  have hB : 0 ≤ B := by unfold B p; positivity
  have hhalf : p ≤ 1 / 2 := by
    have hh : (2 : ℝ) * k ≤ n := by exact_mod_cast hk₂
    apply (div_le_iff₀ hn).2
    linarith
  obtain ⟨hex, _⟩ := exchange_identity n k hk hkn b b hb hb
  have he (X : Row n) (hX : X ∈ slice n k) :
      sV M k b X - σsq = (1 - 2*p)/2 * score Q X + ((score b X)^2 - σsq) / n := by
    obtain ⟨_, hp₁, hp₂⟩ := hex X hX
    have hcard := (mem_powersetCard.mp hX).2
    have hq : score Q X = (∑ i ∈ X, b i ^ 2) - p * ∑ i, b i ^ 2 := by
      simp only [score, Q, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, p]
      ring
    rw [hq]
    unfold sV M
    simp only [card_univ, Fintype.card_fin]
    simp only [score] at hp₁
    change _ - σsq = _
    rw [← hp₁, hp₂]
    change _ - σsq = _
    ring

  have hq : |expectation (slice n k) (fun X => score Q X * f (score b X))| ≤ 4 * B := by
    have hh := smooth_square_pairing hk hkn b hb f hf₁
    dsimp only at hh
    simp only [mean_scale] at hh
    rw [mean_exchange_sum hk hkn (fun i => |b i|^3)] at hh
    change _ ≤ (4 * ((2 * (∑ i, |b i| ^ 3)) / (n : ℝ))) / (2 * κ) at hh
    refine hh.trans ?_
    unfold κ B p
    have hh₀ : 0 ≤ ∑ i, |b i|^3 := sum_nonneg fun _ _ => by positivity
    field_simp
    nlinarith [mul_nonneg hh₀ (sq_nonneg (k : ℝ))]
  have hvar : expectation (slice n k) (fun X => (score b X)^2) = σsq := by
    have hm : expectation (slice n k) (score b) = 0 := by
      have h := smean_linear (M := M) (k := k) (by simpa [M] using hkn.le) b
      unfold smean at h
      rw [expect_eq_sum_div_card] at h
      change expectation (slice n k) (score b) = _ at h
      simpa [M, show ∑ i, b i = 0 from hb] using h
    unfold σsq sliceVariance
    rw [hm]
    simp
  have hσ : 0 ≤ σsq := by
    rw [← hvar]
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hmass : expectation (slice n k) (fun _ => σsq) = σsq := by
    have hne : (slice n k).Nonempty := powersetCard_nonempty.mpr (by simpa using hkn.le)
    unfold expectation
    rw [sum_const, nsmul_eq_mul]
    have hc : ((slice n k).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
    field_simp
  have hu : |expectation (slice n k) (fun X => ((score b X)^2 - σsq) * f (score b X))| ≤ 2 * σsq := by
    refine (mean_abs _ _).trans ((mean_mono (G := fun X => 1 * (score b X)^2 + 1 * σsq) _ ?_).trans_eq ?_)
    · intro X _
      rw [abs_mul, one_mul, one_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hf₀ _)).trans ?_
      have h := abs_sub ((score b X)^2) σsq
      rw [abs_of_nonneg (sq_nonneg (score b X)), abs_of_nonneg hσ] at h
      exact h
    · rw [mean_distrib, hvar, hmass]
      ring
  have hdecomp :
      expectation (slice n k) (fun X => (sV M k b X - σsq) * f (score b X)) =
        ((1 - 2*p)/2) * expectation (slice n k) (fun X => score Q X * f (score b X)) +
          (n : ℝ)⁻¹ * expectation (slice n k) (fun X => ((score b X)^2 - σsq) * f (score b X)) := by
    rw [← mean_distrib]
    unfold expectation
    congr 1
    refine sum_congr rfl fun X hX => ?_
    dsimp only
    rw [he X hX]
    ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  have hcoef : 0 ≤ (1 - 2*p)/2 := by linarith
  simp only [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le), abs_of_nonneg hcoef]
  calc
    _ ≤ ((1 - 2*p)/2) * (4*B) + (n : ℝ)⁻¹ * (2*σsq) := by
      gcongr
    _ ≤ (1/2) * (4 * B) + (n : ℝ)⁻¹ * (2 * σsq) := by
      have hp : 0 ≤ p := div_nonneg hkR.le hn.le
      exact add_le_add (mul_le_mul_of_nonneg_right
        (show (1 - 2 * p) / 2 ≤ 1 / 2 by linarith) (by positivity)) le_rfl
    _ = 2*B + 2*σsq/n := by ring

end WindowCompare
