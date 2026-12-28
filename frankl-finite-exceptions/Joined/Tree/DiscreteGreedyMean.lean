module

public import Joined.Tree.DiscreteGreedyPower

@[expose] public section

open Finset WindowRanks

namespace WindowTree

/-- The linear test discards the disjoint covariance term entirely. The
integer survival norms bound the remaining error even below unit scale. -/
theorem discrete_greedy_mean_from_spreads {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (w' : Λ → ℝ) (X : Ω → ℤ) (Y : ℤ → Ω → ℤ) (X' Z : Λ → ℤ)
    (lo hi low high : ℤ) (hlo : lo ≤ hi) (hlow : low ≤ high)
    (hX : ∀ x, lo ≤ X x ∧ X x ≤ hi) (hY : ∀ i x, low ≤ Y i x ∧ Y i x ≤ high)
    (hX' : ∀ x, lo ≤ X' x ∧ X' x ≤ hi) (hZ : ∀ x, low ≤ Z x ∧ Z x ≤ high)
    (hsame : ∀ f : ℤ → ℝ, (∑ x, w x*f (X x)) = ∑ x, w' x*f (X' x))
    (hfirst : ∀ j ∈ Icc low high, (∑ x, if j ≤ Y lo x then w x else 0) =
      ∑ x, if j ≤ Z x then w' x else 0)
    (μ ν h s t C : ℝ) (hh : 2 < h) (hs : 0 ≤ s) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x)
    (hn : ∑ x, w x = 1) (hn' : ∑ x, w' x = 1)
    (hM : (∑ x, w x*|(X x : ℝ)-μ|^h) ≤ s^h)
    (hN : (∑ x, w' x*|(Z x : ℝ)-ν|^h) ≤ t^h) :
    let d (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y i x then w x else 0
    let o (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y (max lo (i-1)) x then w x else 0
    (∀ i ∈ Icc lo hi, ∀ j ∈ Icc low high, |d i j-o i j| ≤
      C*Real.sqrt (cutoffSurvivalVariance w X i)*Real.sqrt (cutoffSurvivalVariance w' Z j)) →
    |(∑ x, w x*((X x+Y (X x) x : ℤ) : ℝ))-(∑ x, w' x*((X' x+Z x : ℤ) : ℝ))| ≤
      C*(4*(1+1/(h/2-1)))^2*s*t := by
  intro d o hdo
  have hφ (i : ℤ) : (i : ℝ) - ((i-1 : ℤ) : ℝ) = 1 := by push_cast; ring
  have he := integer_merger_difference w w' X Y X' Z lo hi low high hlo hlow
    hX hY hX' hZ hsame hfirst (fun i => (i : ℝ))
  dsimp only at he
  simp only [hφ,sub_self,zero_mul,sum_const_zero,zero_add,one_mul] at he
  rw [he]
  change |∑ j ∈ Icc low high, ∑ i ∈ Icc lo hi, (d i j-o i j)| ≤ _
  have hS := integer_cutoff_survival_interval w X μ h s lo hi hh hs hw hn hM
  have hT := integer_cutoff_survival_interval w' Z ν h t low high hh ht hw' hn' hN
  calc
    _ ≤ ∑ j ∈ Icc low high, ∑ i ∈ Icc lo hi, |d i j-o i j| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ j ∈ Icc low high, ∑ i ∈ Icc lo hi, C*Real.sqrt (cutoffSurvivalVariance w X i)*
        Real.sqrt (cutoffSurvivalVariance w' Z j) :=
      sum_le_sum fun j hj => sum_le_sum fun i hi => hdo i hi j hj
    _ = (C*(∑ i ∈ Icc lo hi, Real.sqrt (cutoffSurvivalVariance w X i)))*
        (∑ j ∈ Icc low high, Real.sqrt (cutoffSurvivalVariance w' Z j)) := by
      simp_rw [← sum_mul,← mul_sum]
    _ ≤ (C*(4*(1+1/(h/2-1))*s))*(4*(1+1/(h/2-1))*t) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hS hC) hT (sum_nonneg fun j _ => Real.sqrt_nonneg _)
        (mul_nonneg hC (by
          have hh' : 0 < h/2-1 := by linarith
          exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hs))
    _ = _ := by ring

end WindowTree
