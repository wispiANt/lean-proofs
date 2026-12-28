module

public import Joined.IntegerMerger
public import Joined.Tree.MergerPowerError
public import Joined.Tree.MergerPowerTest

@[expose] public section

open Finset WindowRanks

namespace WindowTree

set_option maxHeartbeats 700000 in
/-- The finite power comparison before recentering. For the actual
cutoff law, the disjoint term is nonpositive, and the two directed
overlap bounds control the complete first-difference term. -/
theorem discrete_greedy_raw_power {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (w' : Λ → ℝ) (X : Ω → ℤ) (Y : ℤ → Ω → ℤ)
    (X' Z : Λ → ℤ) (lo hi low high : ℤ) (μ ν h p q R C : ℝ)
    (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ hi) (hlow : (low : ℝ) ≤ ν) (hhigh : ν ≤ high)
    (hR₁ : 2+(hi : ℝ)-lo ≤ R) (hR₂ : 2+(high : ℝ)-low ≤ R)
    (hh : 2 ≤ h) (hh₃ : h ≤ 3) (hhp : h < p) (hpq : p.HolderConjugate q)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x)
    (hn : ∑ x, w x = 1) (hn' : ∑ x, w' x = 1)
    (hX : ∀ x, lo ≤ X x ∧ X x ≤ hi) (hY : ∀ i x, low ≤ Y i x ∧ Y i x ≤ high)
    (hX' : ∀ x, lo ≤ X' x ∧ X' x ≤ hi) (hZ : ∀ x, low ≤ Z x ∧ Z x ≤ high)
    (hsame : ∀ f : ℤ → ℝ, (∑ x, w x*f (X x)) = ∑ x, w' x*f (X' x))
    (hfirst : ∀ j ∈ Icc low high, (∑ x, if j ≤ Y lo x then w x else 0) =
      ∑ x, if j ≤ Z x then w' x else 0)
    (hC : 0 ≤ C) :
    let d (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y i x then w x else 0
    let o (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y (max lo (i-1)) x then w x else 0
    let z (i j : ℤ) := ∑ x, if i ≤ X' x ∧ j ≤ Z x then w' x else 0
    let A := cutoffSurvivalVariance w X
    let B := cutoffSurvivalVariance w' Z
    let v := (h-1)*(q/p)
    let M := ∑ x, w x*|(X x : ℝ)-μ|^h
    let N := ∑ x, w' x*|(Z x : ℝ)-ν|^h
    (∀ i ∈ Icc lo hi, ∀ j ∈ Icc low high, d i j ≤ z i j) →
    (∀ i ∈ Icc lo hi, ∀ j ∈ Icc low high,
      |d i j-o i j| ≤ C*(A i)^(1/q : ℝ)*(B j)^(1/p : ℝ) ∧
      |d i j-o i j| ≤ C*(B j)^(1/q : ℝ)*(A i)^(1/p : ℝ)) →
    (∑ x, w x*|((X x+Y (X x) x : ℤ) : ℝ)-(μ+ν)|^h) ≤
      (∑ x, w' x*|((X' x+Z x : ℤ) : ℝ)-(μ+ν)|^h) +
      24*C*((2*3^(h-1))*(2/(1-v))^(1/q : ℝ)*R*(M+N)) := by
  intro d o z A B v M N hd hdo
  have hclip₁ : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have hclip₂ : low ≤ high := by exact_mod_cast hlow.trans hhigh
  let φ (i : ℤ) := |(i : ℝ)-(μ+ν)|^h
  let δ (i : ℤ) := φ i-φ (i-1)
  have he := integer_merger_difference w w' X Y X' Z lo hi low high hclip₁ hclip₂
    hX hY hX' hZ hsame hfirst φ
  change (∑ x, w x*φ (X x+Y (X x) x))-(∑ x, w' x*φ (X' x+Z x)) =
    ∑ j ∈ Icc low high, ((∑ i ∈ Icc lo hi, (δ (i+j)-δ (i+j-1))*(d i j-z i j)) +
      ∑ i ∈ Icc lo hi, δ (i+j-1)*(d i j-o i j)) at he
  have hcov :
      (∑ j ∈ Icc low high, ∑ i ∈ Icc lo hi, (δ (i+j)-δ (i+j-1))*(d i j-z i j)) ≤ 0 :=
    sum_nonpos fun j hj => sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos
      (by
        have ht := merger_power_second_difference (i+j) (μ+ν) h (by linarith)
        change 0 ≤ (φ (i+j)-φ (i+j-1))-(φ (i+j-1)-φ (i+j-2)) at ht
        simpa only [δ, show (i+j-1)-1 = i+j-2 by omega] using ht)
      (sub_nonpos.mpr (hd i hi j hj))
  have hweight (i : ℤ) (_ : i ∈ Icc lo hi) (j : ℤ) (_ : j ∈ Icc low high) :
      |δ (i+j-1)| ≤ 12*((1+|(i : ℝ)-μ|)^(h-1)+(1+|(j : ℝ)-ν|)^(h-1)) := by
    simpa only [δ,φ,show (i+j-1)-1 = i+j-2 by omega] using
      merger_power_first_difference i j μ ν h hh hh₃
  have hchange := merger_weighted_rank_error w w' X Z lo hi low high μ ν h p q R C 12
    hlo hhi hlow hhigh hR₁ hR₂ (by linarith) hhp hpq hw hw' hn hn' hC (by norm_num)
    (fun i j => δ (i+j-1)) (fun i j => d i j-o i j) hweight hdo
  rw [sum_comm] at hchange
  change |∑ j ∈ Icc low high, ∑ i ∈ Icc lo hi, δ (i+j-1)*(d i j-o i j)| ≤
    2*12*C*((2*3^(h-1))*(2/(1-v))^(1/q : ℝ)*R*(M+N)) at hchange
  rw [sum_add_distrib] at he
  have hchange' := (le_abs_self _).trans hchange
  change (∑ x, w x*φ (X x+Y (X x) x)) ≤
    (∑ x, w' x*φ (X' x+Z x))+24*C*((2*3^(h-1))*(2/(1-v))^(1/q : ℝ)*R*(M+N))
  linarith only [he,hcov,hchange']

end WindowTree
