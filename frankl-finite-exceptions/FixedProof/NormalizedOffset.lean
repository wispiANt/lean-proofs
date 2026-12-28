module

public import FixedProof.NormalizedScores
public import FixedProof.CutScales

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- Expand the original direction in terms of the normalized chain score
and the layer offset. This is the exact identity in Lemma 61. -/
theorem normalized_offset {n m : ℕ} {a : Fin n → ℝ} (hm : 0 < m)
    (hn : m < n) (total : ∑ i, a i = 0)
    {X : Finset (Fin n)} {d K : ℕ} {j : ℤ}
    (cardX : X.card = d) (cardI : ((X ∩ inside n m).card : ℤ) = K + j)
    (pos : 0 < lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)) :
    let Δ := lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)
    lin a X / Δ = lin (normalizedScore m a) X - (j : ℝ) + ((d : ℝ) * (m / n : ℝ) - K) := by
  classical
  let I := inside n m
  let M : ℝ := m
  let N : ℝ := (n - m : ℕ)
  let μ := lin a I / M
  let ν := lin a Iᶜ / N
  let Δ := ν - μ
  have hm0 : 0 < M := by unfold M; positivity
  have hN0 : 0 < N := by unfold N; exact_mod_cast (show 0 < n - m by omega)
  have sumMN : M + N = (n : ℝ) := by dsimp [M, N]; rw [Nat.cast_sub hn.le]; ring
  have n0 : (n : ℝ) ≠ 0 := by rw [← sumMN]; positivity
  have hΔ : 0 < Δ := pos
  have sidesum := split_sides (m := m) a
  rw [total] at sidesum
  have balance : M * μ + N * ν = 0 := by
    unfold μ ν
    rw [mul_div_cancel₀ _ hm0.ne', mul_div_cancel₀ _ hN0.ne']
    exact sidesum.symm
  have inside_coeff : μ / Δ = -N / n := by
    rw [div_eq_div_iff hΔ.ne' n0]
    rw [← sumMN]
    dsimp only [Δ]
    linarith only [balance]
  have outside_coeff : ν / Δ = M / n := by
    rw [div_eq_div_iff hΔ.ne' n0]
    rw [← sumMN]
    dsimp only [Δ]
    linarith only [balance]
  have coord (x : Fin n) : a x / Δ = normalizedScore m a x +
      (if x ∈ I then -N / n else M / n) := by
    have e : x ∈ I ↔ x.val < m := mem_inside
    change a x / Δ = (a x - ite (x.val < m) μ ν) / Δ + _
    simp only [e, sub_div]
    split_ifs
    · rw [inside_coeff, sub_add_cancel]
    · rw [outside_coeff, sub_add_cancel]
  change lin a X / Δ = _
  unfold lin
  rw [sum_div, sum_congr rfl fun x _ => coord x, sum_add_distrib]
  have eq (x : Fin n) : (if x ∈ I then -N / n else M / n) =
      (if x ∈ I then -N / n else 0) + (if x ∉ I then M / n else 0) := by split_ifs <;> simp_all
  simp_rw [eq]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hI : X.filter (· ∈ I) = X ∩ I := by ext; simp [I]
  have hO : X.filter (· ∉ I) = X \ I := by ext; simp [I]
  rw [hI, hO]
  have hi : ((X ∩ I).card : ℝ) = (K : ℝ) + j := by exact_mod_cast cardI
  have ho : ((X \ I).card : ℝ) = d - (K + j : ℝ) := by
    have hc := card_sdiff_add_card_inter X I
    have h' : ((X \ I).card : ℝ) + (X ∩ I).card = d := by exact_mod_cast hc.trans cardX
    rw [hi] at h'
    linarith
  rw [hi, ho, show N = (n : ℝ) - m by dsimp [N]; exact Nat.cast_sub hn.le]
  dsimp [M]
  field_simp
  <;> ring

/-- The offset correction in the strict-region comparison is at most t
at every admissible cut. -/
theorem cut_offset_correction {r : ℕ} {x : Data r} {m K : ℕ} {η : ℝ}
    {F : Finset (Finset (Fin x.n))} (cut : Cut r x.n x.t x.u x.d m K x.h η F) :
    0 ≤ ((x.d : ℝ) * (m / x.n : ℝ) - K) ∧
      ((x.d : ℝ) * (m / x.n : ℝ) - K) ≤ x.t := by
  have r3 := cut.r3
  have n0 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have Mr : (m : ℝ) = x.t + r * K := by exact_mod_cast cut.hm
  have ueq : (x.u : ℝ) + x.n = r * x.d := by exact_mod_cast cut.hu
  have r0 : (0 : ℝ) < r := by linarith
  have t0 : (0 : ℝ) < x.t := by linarith [x.t_real]
  have offset : (x.d : ℝ) * (m / x.n : ℝ) - K =
      ((x.t : ℝ) + x.u * (m / x.n : ℝ)) / r := by
    have e : (r : ℝ) * (x.d * m - K * x.n) = (x.n : ℝ) * x.t + x.u * m := by
      calc
        _ = ((r : ℝ) * x.d) * m - ((r : ℝ) * K) * x.n := by ring
        _ = _ := by rw [← ueq, show (r : ℝ) * K = m - x.t by linarith only [Mr]]; ring
    field_simp
    linarith only [e]
  have uw : (x.u : ℝ) * (m / x.n : ℝ) ≤ 2 * x.t := by
    have hi := (range_two_width cut).2
    have den : 0 < (2 * x.t + x.u : ℝ) := by positivity
    unfold Data.w at hi
    rw [← mul_div_assoc, le_div_iff₀ den] at hi
    rw [← mul_div_assoc, div_le_iff₀ n0]
    nlinarith only [hi, mul_nonneg (show (0 : ℝ) ≤ m by positivity) t0.le]
  rw [offset]
  constructor
  · positivity
  · rw [div_le_iff₀ r0]
    have ht_mul := mul_le_mul_of_nonneg_right r3 t0.le
    linarith only [uw, ht_mul]

end Last
