module

public import Joined.FrozenSplitProductVariance

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

private theorem equal_slice_inclusion_factor_bound (n k i : ℕ) (hk : 0 < k) (hn : k+k ≤ n) :
    let p := (k.descFactorial i : ℝ)*(n-(k+k)).descFactorial i /
      (((k+k).descFactorial i : ℝ)*(n-k).descFactorial i)
    0 ≤ p ∧ p ≤ (1/2 : ℝ)^i := by
  intro p
  refine ⟨by dsimp [p]; positivity,?_⟩
  have H := WindowSlices.inclusion_multiplier_le (Nat.le_add_right k k) hn (i := i)
  have hR : (k : ℝ)/((k+k : ℕ) : ℝ) = 1/2 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    ring
  rwa [hR] at H

private theorem equal_slice_disjoint_factor_bound (n k i : ℕ) (hk : 0 < k) (hn : 9*k ≤ n) :
    |(-1 : ℝ)^i*Last.fall n k k i| ≤ (1/8 : ℝ)^i := by
  have hD := Last.Lev.cf_le (A := k) (B := k) (M := n) (j := i) (by omega) (by omega)
  have hk' : (k : ℝ) ≤ (n : ℝ)/9 := by
    have H : (9 : ℝ)*k ≤ n := by exact_mod_cast hn
    linarith
  have hN : k ≤ n := by omega
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (k : ℝ)/(n-k : ℕ) ≤ (1/8 : ℝ) := by
    rw [Nat.cast_sub hN]
    apply (div_le_iff₀ _).mpr <;> linarith
  have h0 : 0 ≤ (k : ℝ)/(n-k : ℕ) := by positivity
  have hFall : 0 ≤ Last.fall n k k i := by unfold Last.fall; positivity
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hFall]
  exact hD.trans (pow_le_pow_left₀ h0 hp _)

/-- At low occupancy, a bidegree of total degree at least two retains a
uniform fraction of its squared norm after the aggregate is revealed. -/
theorem frozen_split_high_bidegree_retains_variance {n m k l i j : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hn : 9*k ≤ n) (hm : 9*l ≤ m) (hij : 2 ≤ i+j)
    (F : Row n → Row m → ℝ)
    (hi : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => F U V))
    (hj : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (F U)) :
    (1/2 : ℝ)*(𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2) ≤
    𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (F U V+F (A \ U) (B \ V)-2*(𝔼 U' ∈ A.powersetCard k, 𝔼 V' ∈ B.powersetCard l, F U' V'))^2 := by
  rw [frozen_split_bidegree_variance (by omega) (by omega) F hi hj]
  apply mul_le_mul_of_nonneg_right _ (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)
  have hMu := mul_le_mul (equal_slice_inclusion_factor_bound n k i hk (by omega)).2
    (equal_slice_inclusion_factor_bound m l j hl (by omega)).2
    (equal_slice_inclusion_factor_bound m l j hl (by omega)).1
    (pow_nonneg (by norm_num) i)
  rw [← pow_add] at hMu
  have hMu' := hMu.trans (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) hij)
  have hLam := mul_le_mul (equal_slice_disjoint_factor_bound n k i hk hn)
    (equal_slice_disjoint_factor_bound m l j hl hm) (abs_nonneg _) (pow_nonneg (by norm_num) i)
  rw [← abs_mul,← pow_add] at hLam
  have hLam' := hLam.trans (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/8 : ℝ)) (by norm_num) hij)
  have hLo := (abs_le.mp hLam').1
  norm_num at hLo hMu' ⊢
  linarith only [hLo,hMu']

end WindowRanks
