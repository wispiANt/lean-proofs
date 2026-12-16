module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace FH
open Finset Real
set_option maxHeartbeats 800000

def pref (k : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range k, x i

lemma abel {x y w : ℕ → ℝ} {k : ℕ}
    (hw : ∀ i < k, 0 ≤ w i) (hm : ∀ i j, i ≤ j → j < k → w j ≤ w i)
    (h : ∀ l ≤ k, pref l x ≤ pref l y) :
    pref k (fun i => w i * x i) ≤ pref k (fun i => w i * y i) := by
  induction k generalizing w with
  | zero => simp [pref]
  | succ k ih =>
    have q := ih (w := fun i => w i - w k)
      (fun i hi => sub_nonneg.mpr (hm i k hi.le (by omega)))
      (fun i j h₁ h₂ => sub_le_sub (hm i j h₁ (by omega)) le_rfl)
      (fun l hl => h l (by omega))
    have e (a : ℕ → ℝ) : pref (k+1) (fun i => w i * a i) =
        pref k (fun i => (w i - w k) * a i) + w k * pref (k+1) a := by
      simp only [pref,sum_range_succ,sub_mul,sum_sub_distrib,← mul_sum]
      ring
    rw [e,e y]
    exact add_le_add q (mul_le_mul_of_nonneg_left (h _ le_rfl) (hw k (by omega)))

lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rw [← log_div hb.ne' ha.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at h

/-- Eliminate the block spectrum using the log product bounds at all prefixes. -/
theorem eliminate {c l z : ℕ → ℝ} {k : ℕ} {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1)
    (hc : ∀ i < k, 0 < c i) (hl : ∀ i < k, 0 < l i) (hz : ∀ i < k, 0 < z i)
    (hm : ∀ i j, i ≤ j → j < k → c j ≤ c i)
    (blocks : pref k l ≤ pref k c)
    (logs : ∀ j ≤ k, pref j (fun i => log (c i)) ≤
      pref j (fun i => (1-u)*log (l i) + u*log (z i))) :
    pref k c ≤ pref k z := by
  have q := abel (fun i hi => (hc i hi).le) hm logs
  have t : pref k (fun i => c i * ((1-u)*log (l i) + u*log (z i))) ≤
      pref k (fun i => c i * log (c i) + (1-u)*(l i-c i) + u*(z i-c i)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    linarith only [mul_le_mul_of_nonneg_left (tangent (hc i h) (hl i h)) (sub_nonneg.mpr hu'),
      mul_le_mul_of_nonneg_left (tangent (hc i h) (hz i h)) hu.le]
  have g := q.trans t
  simp only [pref,sum_add_distrib,← mul_sum,sum_sub_distrib] at g
  apply le_of_mul_le_mul_left _ hu
  unfold pref at *
  linarith only [g,mul_le_mul_of_nonneg_left blocks (sub_nonneg.mpr hu')]

lemma young {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 1 ≤ r) :
    a ^ (r-1) * b ≤ (1-1/r) * a ^ r + (1/r) * b ^ r := by
  have h : 0 < r := by linarith
  have g := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr (div_le_one_of_le₀ hr h.le)) ((one_div_pos.mpr h).le)
      (Real.rpow_nonneg ha.le r) (Real.rpow_nonneg hb.le r) (show 1-1/r+1/r = 1 by ring)
  rwa [← Real.rpow_mul ha.le,← Real.rpow_mul hb.le,
    show r*(1-1/r) = r-1 by field_simp,
    show r*(1/r) = 1 by field_simp,Real.rpow_one] at g

/-- The mass of a projection is bounded both coordinatewise and in total.
Only the first k entries of z are used. -/
theorem powered {l z p : ℕ → ℝ} {k N : ℕ} {r : ℝ} (hr : 1 ≤ r) (hk : k ≤ N)
    (hl : ∀ i < N, 0 < l i) (hz : ∀ i < k, 0 < z i)
    (hm : ∀ i j, i ≤ j → j < N → l j ≤ l i)
    (hp : ∀ i < N, 0 ≤ p i) (cap : ∀ i < N, p i ≤ l i)
    (mass : pref N p ≤ pref k z) (blocks : ∀ j ≤ k, pref j l ≤ pref j z) :
    pref N (fun i => l i ^ (r-1) * p i) ≤ pref k (fun i => z i ^ r) := by
  let w := fun i => l i ^ (r-1)
  have nn : ∀ i < N, 0 ≤ w i := fun i hi => Real.rpow_nonneg (hl i hi).le _
  have mono : ∀ i j, i ≤ j → j < N → w j ≤ w i := fun i j a b =>
    Real.rpow_le_rpow (hl j b).le (hm i j a b) (sub_nonneg.mpr hr)
  let y := fun i => if i < k then z i else 0
  have trunc (a : ℕ → ℝ) (j : ℕ) (hj : k ≤ j) :
      pref j (fun i => a i * y i) = pref k (fun i => a i * z i) := by
    unfold pref
    rw [← sum_subset (range_mono hj) (f := fun i => a i * y i)
      (fun i _ hi => by simp [y,show ¬i < k by simpa using hi])]
    exact sum_congr rfl fun i hi => by simp [y,mem_range.mp hi]
  have step := abel (x := p) (y := y) nn mono (by
    intro j hj
    rcases le_total j k with a|a
    · refine le_trans (b := pref j l) (sum_le_sum fun i hi => cap i (by
        have := mem_range.mp hi; omega)) ((blocks j a).trans ?_)
      exact le_of_eq (sum_congr rfl fun i hi => by simp [y,(mem_range.mp hi).trans_le a])
    · have e : pref j y = pref k z := by simpa using trunc (fun _ => 1) j a
      rw [e]
      exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hj)
        (fun i hi _ => hp i (mem_range.mp hi))) mass)
  rw [trunc w N hk] at step
  apply step.trans
  have aux := abel (fun i hi => nn i (hi.trans_le hk))
    (fun i j a b => mono i j a (b.trans_le hk)) blocks
  have eq : pref k (fun i => w i * l i) = pref k (fun i => l i ^ r) := by
    apply sum_congr rfl
    intro i hi
    change l i ^ (r-1) * l i = l i ^ r
    rw [← Real.rpow_add_one (hl i ((mem_range.mp hi).trans_le hk)).ne', sub_add_cancel]
  rw [eq] at aux
  have g : pref k (fun i => w i * z i) ≤
      pref k (fun i => (1-1/r)*l i ^ r + (1/r)*z i ^ r) :=
    sum_le_sum fun i hi => young (hl i ((mem_range.mp hi).trans_le hk)) (hz i (mem_range.mp hi)) hr
  have h : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (one_div_pos.mpr h)
  unfold pref at *
  simp only [sum_add_distrib,← mul_sum] at g
  linarith only [g,mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr (div_le_one_of_le₀ hr h.le))]
end FH
