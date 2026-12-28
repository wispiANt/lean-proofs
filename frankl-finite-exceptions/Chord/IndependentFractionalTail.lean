module

public import Chord.FractionalVertex
public import Chord.IndependentBenchmarkRealization
public import Chord.IndependentConditionHead

@[expose] public section

/-! The two exceptional quotas for the range vector (1,1,2/3,2/3,2/3,2/3)
have exactly the two-group binomial tail used in the rational certificate. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

private theorem independentLowerTail_scaled_bernoulli_const {d k : ℕ} (hk : k ≤ d)
    (p : I) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hw₀ : 0 < w)
    {b : ℝ} (hb₀ : (k : ℝ) ≤ b/w) (hb₁ : b/w < (k : ℝ)+1) :
    independentLowerTail (fun _ : Fin d => weightedBernoulliUnit p hw) b = binCDF d k p := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [← independentLowerTail_bernoulli_const hk p (fun _ => h1) (fun _ => rfl) hb₀ hb₁]
  rw [weightedBernoulli_lowerTail, weightedBernoulli_lowerTail]
  congr 1
  ext y
  change (∑ i : Fin d, w*y i) ≤ b ↔ (∑ i : Fin d, 1*y i) ≤ b/w
  rw [← Finset.mul_sum]
  simp only [one_mul, le_div_iff₀ hw₀, mul_comm w]

private theorem independentLowerTail_congr_measure {d : ℕ} {m r : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (ρ : ∀ i, UnitLaw (r i))
    (he : ∀ i, (μ i).measure = (ρ i).measure) (b : ℝ) :
    independentLowerTail μ b = independentLowerTail ρ b := by
  unfold independentLowerTail
  simp_rw [he]

theorem independentLowerTail_fractional_front {m : Fin 6 → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (p q : I)
    (hp₀ : (μ 0).measure = Ber((1 : ℝ),0,p))
    (hp₁ : (μ 1).measure = Ber((1 : ℝ),0,p))
    (hq : ∀ i : Fin 4, (μ i.succ.succ).measure = Ber((2/3 : ℝ),0,q))
    {T : ℕ} (hT : T = 6 ∨ T = 8) :
    independentLowerTail μ ((T : ℝ)/3) = fractionalVertexTail T p q := by
  have hw : (2/3 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  let ν (_ : Fin 4) := weightedBernoulliUnit q hw
  have hN (b : ℝ) :
      independentLowerTail (fun i : Fin 4 => μ i.succ.succ) b = independentLowerTail ν b :=
    independentLowerTail_congr_measure _ _ hq b
  rw [independentLowerTail_equal_range_pair μ _ 1 p p hp₀ hp₁, hN, hN, hN]
  rcases hT with rfl | rfl
  · rw [independentLowerTail_scaled_bernoulli_const (k := 3) (by decide) q hw (by norm_num)
      (by norm_num) (by norm_num),
      independentLowerTail_scaled_bernoulli_const (k := 1) (by decide) q hw (by norm_num)
        (by norm_num) (by norm_num),
      independentLowerTail_scaled_bernoulli_const (k := 0) (by decide) q hw (by norm_num)
        (by norm_num) (by norm_num)]
    norm_num [fractionalVertexTail, bernoulliPairAverage, binCDF, Finset.sum_range_succ, Nat.choose]
    ring
  · rw [independentLowerTail_scaled_bernoulli_const (k := 4) (by decide) q hw (by norm_num)
      (by norm_num) (by norm_num),
      independentLowerTail_scaled_bernoulli_const (k := 2) (by decide) q hw (by norm_num)
        (by norm_num) (by norm_num),
      independentLowerTail_scaled_bernoulli_const (k := 1) (by decide) q hw (by norm_num)
        (by norm_num) (by norm_num)]
    norm_num [fractionalVertexTail, bernoulliPairAverage, binCDF, Finset.sum_range_succ, Nat.choose]
    ring

end Chord
