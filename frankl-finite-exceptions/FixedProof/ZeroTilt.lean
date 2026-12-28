module

public import FixedProof.Compose.L59

@[expose] public section

open Finset LastTools

namespace Last.Signs

variable {r n m t u d K L : ℕ}

/-- The second Gaussian in the prescribed sign comparison. -/
theorem scalarGaussian_sign (hr : 3 ≤ r) (lamRate y : ℝ) :
    Last.scalarGaussian r (2 * lamRate * ((r : ℝ) - 1) / r) y = Real.exp (-2 * lamRate * y ^ 2) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (r : ℝ) ≠ 0 := by linarith
  have r1 : (r : ℝ) - 1 ≠ 0 := by linarith
  unfold Last.scalarGaussian
  congr 1
  field_simp [r0, r1]

theorem zero_tilt_is_uniform (s : Last.Frame r n t u d m K L) :
    Last.tilt n m t u (fun _ => 0) = (fun _ _ => 1) := by
  funext H R
  have ht := s.ht
  have hm := s.hm
  have hN := s.mn
  have hole : t - 1 ≤ (Last.inside n m).card := by rw [Last.card_inside s.mln]; omega
  have repeatLabel : u + t - 1 ≤ (Last.inside n m)ᶜ.card := by
    rw [Last.card_outside s.mln]
    omega
  have weights : Last.wt m (fun _ : Fin n => 0) = fun _ => 1 := by
    funext x
    unfold Last.wt
    split <;> norm_num
  have one (I A : Finset (Fin n)) (D : ℕ) (fit : D ≤ I.card) :
      Last.Greedy.dens I (fun _ => 1) D A = 1 := by
    unfold Last.Greedy.dens es
    simp only [prod_const_one, mul_one, sum_const, card_powersetCard, nsmul_eq_mul]
    exact div_self (by exact_mod_cast (Nat.choose_pos fit).ne')
  unfold Last.tilt
  rw [weights, one _ _ _ hole, one _ _ _ repeatLabel, mul_one]

theorem mildly_zero {c : Fin n → ℝ} {S h A : ℝ}
    (U : Last.Long r n t u d m K L c S h A) :
    Last.Mildly r n t u m (fun _ => 0) 1 (A * h) (A * h) := by
  have hA : 0 ≤ A := by linarith [U.A1]
  have hκ : 0 ≤ A * h := mul_nonneg hA U.hh
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast U.frame.hr
  have r0 : (0 : ℝ) < r := by linarith
  have small : 20 * (r : ℝ) * (A * h) ≤ 1 := by
    have hι : 6 * A * h ≤ 1 / (16 * (r : ℝ) ^ 2) := by
      have h := U.small
      linarith only [h, show 0 ≤ 6 * A * (1 / (m : ℝ)) by positivity]
    rw [le_div_iff₀ (by positivity : 0 < 16 * (r : ℝ) ^ 2)] at hι
    have hr : (20 : ℝ) * r ≤ 96 * r ^ 2 := by nlinarith only [r3, sq_nonneg ((r : ℝ) - 3)]
    have := mul_le_mul_of_nonneg_right hr hκ
    nlinarith only [hι, this]
  constructor
  · norm_num
  · norm_num
  · intro _ _
    norm_num
  · intro _ _
    norm_num
  · exact (show ((t - 1 : ℕ) : ℝ) ≤ t by exact_mod_cast Nat.sub_le t 1).trans U.ht
  · rw [Nat.cast_sub (by have := U.frame.ht; omega : 1 ≤ u + t), Nat.cast_add, Nat.cast_one]
    linarith only [U.hu]
  · exact hκ
  · simp [Last.normSq]
  · exact small
  · simp only [Last.normSq, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
      sum_const_zero, Real.sqrt_zero]
    positivity
  · simp only [Last.normSq, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
      sum_const_zero, Real.sqrt_zero]
    positivity

/-- Corollary 59 on the ordinary uniform chain, at zero tilt. The
second Gaussian of the sign comparison is obtained by choosing the
rate a so that a r/(r-1) = 2 lambda. -/
theorem uniform_corollary59 {A lo hi : ℝ} (lo₀ : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, lo ≤ a → a ≤ hi →
      ∀ {n m d K L t u : ℕ} {c : Fin n → ℝ} {S h ε U₄ E : ℝ}
      (U : Last.Long r n t u d m K L c S h A)
      (f : Last.Test n m d K ((r - 1) * L) L) (ht : 2 ≤ t)
      {rep : Finset ℕ} (hrep : rep ⊆ range r) (two : rep.card = 2)
      (hU : Last.avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄)
      (hE : Last.avg n m (fun σ => ((f.cut σ : ℝ) - Last.lin c (Last.chain m d σ K)) ^ 2) ≤ E)
      (_hmom : ∀ i < r, Last.dmean n m t u (fun _ _ => 1)
        (fun σ => (f.rowCut (Last.repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
      (_exc : Last.dmean n m t u (fun H R => by
        classical exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤ ε),
      (r : ℝ) * Last.chainTestAvg f c (Last.scalarGaussian r a) ≤
        C * ((r * Last.Comp.cst r (6 * A) + r * (6 * A)) *
          (Last.Comp.Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) +
        Last.scoreComparisonError r (2 * (a * ((r : ℝ) / ((r : ℝ) - 1)))) 1
          (Last.tiltVariance r (A * h) 1 (fun _ : Fin n => 0)) U₄ (Last.scoreEight m c)
          (Last.designationGap m A (A * h) 1 (fun _ : Fin n => 0) c)
          E (Last.tiltShiftError m (n - m) (A * h) (A * h) 1 (fun _ : Fin n => 0) c) := by
  obtain ⟨C, C₀, compare⟩ := Last.corollary59 (r := r) (A := A) (hi := hi) lo₀
  refine ⟨C, C₀, ?_⟩
  intro a ha hhi n m d K L t u c S h ε U₄ E U f ht rep hrep two hU hE hmom exc
  have hm := U.frame.hm
  have hs := U.frame.mn
  have qi : |((t - 1 : ℕ) : ℝ) / m - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast (show t - 1 ≤ m by omega)) (Nat.cast_nonneg _)
  have qo : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast (show u + t - 1 ≤ n - m by omega)) (Nat.cast_nonneg _)
  have weight (x : Fin n) : Last.wt m (fun _ => 0) x ≤ 1 := by
    unfold Last.wt
    split <;> norm_num
  have law := zero_tilt_is_uniform U.frame
  have result := compare ha hhi U f (mildly_zero U) ht hrep two
    (W := 1) (by norm_num) weight qi qo hU hE
    (by simpa only [law] using hmom) (by simpa only [law] using exc)
  simpa only [zero_mul, sum_const_zero, mul_zero, add_zero] using result

end Last.Signs
