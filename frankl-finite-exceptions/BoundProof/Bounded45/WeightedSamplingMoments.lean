module

public import BoundProof.Bounded45.SamplingCoefficients
public import BoundProof.First45.Label

@[expose] public section

/-! Moment bounds for a weighted sample of fixed size, before taking a limit. -/

namespace Bounded45

open Finset First45 LastStretch One31
open scoped BigOperators

private theorem avg_inclusion {n d : ℕ} (B : Finset ℕ)
    (hB : B ⊆ range n) :
    avg (range n) d (fun X => ind (B ⊆ X)) = inclusionProbability n d B.card := by
  classical
  rw [avg, ← card_filter_ind]
  simp only [card_range, inclusionProbability]
  split_ifs with h
  · rw [card_super hB h, card_range]
  · rw [card_super_zero (lt_of_not_ge h), Nat.cast_zero, zero_div]

private theorem avg_mem_eq {n d x : ℕ} (hn : 0 < n) (hd : d ≤ n) (hx : x ∈ range n) :
    avg (range n) d (fun X => ind (x ∈ X)) = (d : ℝ) / n := by
  have he := avg_inclusion (d := d) {x} (singleton_subset_iff.mpr hx)
  simp only [singleton_subset_iff, card_singleton] at he
  rw [he, inclusionProbability]
  by_cases h : 1 ≤ d
  · rw [ite_eq_left h]
    have hc : (n.choose d : ℝ) * d = (n : ℝ) * (n - 1).choose (d - 1) := by
      exact_mod_cast (show n.choose d * d = n * (n - 1).choose (d - 1) by
        simpa only [Nat.choose_one_right] using (Nat.choose_mul (n := n) h))
    have hc₀ : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hc₀, hn₀]
    linarith
  · have : d = 0 := by omega
    simp [this]

private theorem avg_two_mem_le {n d x y : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (hx : x ∈ range n) (hy : y ∈ range n) (hxy : x ≠ y) :
    avg (range n) d (fun X => ind (x ∈ X) * ind (y ∈ X)) ≤ ((d : ℝ) / n) ^ 2 := by
  have hsub : {x, y} ⊆ range n := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have he := avg_inclusion (d := d) {x, y} hsub
  have hprod : (fun X : Finset ℕ => ind (x ∈ X) * ind (y ∈ X)) =
      fun X => ind ({x, y} ⊆ X) := by
    funext X
    rw [insert_subset_iff, singleton_subset_iff]
    by_cases hx' : x ∈ X <;> by_cases hy' : y ∈ X <;> simp [ind, hx', hy']
  rw [hprod, he, card_pair hxy]
  exact inclusionProbability_le hn hd 2

private theorem weightedSum_mean {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) (w : ℕ → ℝ) :
    avg (range n) d (fun X => ∑ x ∈ X, w x) = ((d : ℝ) / n) * ∑ x ∈ range n, w x := by
  calc
    _ = avg (range n) d (fun X => ∑ x ∈ range n, w x * ind (x ∈ X)) := by
      apply avg_congr
      intro X hX _
      simp only [ind, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr hX]
    _ = _ := by
      rw [avg_sum, mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [avg_mul_left, avg_mem_eq hn hd hx, mul_comm]

private theorem weightedSum_second_le {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) (w : ℕ → ℝ)
    (hw : ∀ x ∈ range n, 0 ≤ w x ∧ w x ≤ 1) :
    avg (range n) d (fun X => (∑ x ∈ X, w x) ^ 2) ≤
      (((d : ℝ) / n) * ∑ x ∈ range n, w x) ^ 2 +
        ((d : ℝ) / n) * ∑ x ∈ range n, w x := by
  classical
  let p : ℝ := (d : ℝ) / n
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have heq : avg (range n) d (fun X => (∑ x ∈ X, w x) ^ 2) =
      ∑ x ∈ range n, ∑ y ∈ range n, w x * w y *
        avg (range n) d (fun X => ind (x ∈ X) * ind (y ∈ X)) := by
    have hsum : ∀ X ⊆ range n, (∑ x ∈ X, w x) = ∑ x ∈ range n, w x * ind (x ∈ X) := by
      intro X hX
      simp only [ind, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hX]
    calc
      _ = avg (range n) d (fun X => ∑ x ∈ range n, ∑ y ∈ range n,
          w x * w y * (ind (x ∈ X) * ind (y ∈ X))) := by
        apply avg_congr
        intro X hX _
        rw [hsum X hX, pow_two, sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by
        rw [avg_sum]
        apply sum_congr rfl
        intro x _
        rw [avg_sum]
        exact sum_congr rfl fun y _ => avg_mul_left _
  rw [heq]
  have hbound (x : ℕ) (hx : x ∈ range n) (y : ℕ) (hy : y ∈ range n) :
      w x * w y * avg (range n) d (fun X => ind (x ∈ X) * ind (y ∈ X)) ≤
        w x * w y * p ^ 2 + (if x = y then p * w x else 0) := by
    by_cases hxy : x = y
    · subst y
      have h : (fun X : Finset ℕ => ind (x ∈ X) * ind (x ∈ X)) = fun X => ind (x ∈ X) := by
        funext X
        by_cases hx' : x ∈ X <;> simp [ind, hx']
      rw [h, avg_mem_eq hn hd hx, if_pos rfl]
      have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw x hx).1 (hw x hx).2) hp
      change w x * w x * p ≤ w x * w x * p ^ 2 + p * w x
      nlinarith [mul_nonneg (mul_nonneg (hw x hx).1 (hw x hx).1) (sq_nonneg p)]
    · rw [if_neg hxy, add_zero]
      exact mul_le_mul_of_nonneg_left (avg_two_mem_le hn hd hx hy hxy)
        (mul_nonneg (hw x hx).1 (hw y hy).1)
  refine (sum_le_sum fun x hx => sum_le_sum (hbound x hx)).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq]
  have hdiag : (∑ x ∈ range n, if x ∈ range n then p * w x else 0) =
      ∑ x ∈ range n, p * w x := sum_congr rfl fun x hx => by rw [ite_eq_left hx]
  rw [hdiag]
  rw [sum_comm]
  simp_rw [mul_assoc, ← sum_mul, ← mul_sum]
  rw [← sum_mul]
  ring

/-- A positive lower-tail density bounds the normalized weighted mass
directly in the finite sampling problem. -/
theorem weightedMass_finite {n d r : ℕ} (hn : 0 < n) (hd : d ≤ n) (hr : 0 < r)
    (w : ℕ → ℝ) (hw : ∀ x ∈ range n, 0 ≤ w x ∧ w x ≤ 1)
    {c l v : ℝ} (hc : 1 < c) (hc_eq : c = (r : ℝ) * d / n) (hl : 0 ≤ l) (hv : 0 < v)
    {G : Finset (Finset ℕ)} (hG : G ⊆ (range n).powersetCard d)
    (hGcard : v * (n.choose d : ℝ) ≤ G.card)
    (htail : ∀ X ∈ G, ∑ x ∈ X, w x ≤ (∑ x ∈ range n, w x) / r - l) :
    (∑ x ∈ range n, w x) / r ≤ c / (v * (c - 1) ^ 2) := by
  classical
  let W := ∑ x ∈ range n, w x
  let x := W / (r : ℝ)
  have hx : 0 ≤ x := div_nonneg (sum_nonneg fun y hy => (hw y hy).1) (Nat.cast_nonneg _)
  by_cases hx₀ : x = 0
  · change x ≤ _
    rw [hx₀]
    positivity
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx₀)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ : (d : ℝ) / n * W = c * x := by
    dsimp [x]
    rw [hc_eq]
    field_simp [hrR.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  let F (X : Finset ℕ) := (∑ y ∈ X, w y) - c * x
  have hmean := weightedSum_mean hn hd w
  change _ = (d : ℝ) / n * W at hmean
  rw [hμ] at hmean
  have hsecond := weightedSum_second_le hn hd w hw
  change _ ≤ ((d : ℝ) / n * W) ^ 2 + (d : ℝ) / n * W at hsecond
  rw [hμ] at hsecond
  have havg : avg (range n) d (fun X => F X ^ 2) ≤ c * x := by
    have he : (fun X => F X ^ 2) = fun X =>
        (∑ y ∈ X, w y) ^ 2 - (2 * (c * x) * ∑ y ∈ X, w y) + (c * x) ^ 2 := by
      funext X
      dsimp [F]
      ring
    rw [he, avg_add, avg_sub, avg_mul_left, hmean,
      avg_const (by simpa only [card_range] using hd)]
    linarith only [hsecond]
  let a := (c - 1) * x
  have ha : 0 < a := mul_pos (sub_pos.mpr hc) hx'
  let E := ((range n).powersetCard d).filter (fun X => a ^ 2 ≤ F X ^ 2)
  have hsub : G ⊆ E := by
    intro X hX
    have h := htail X hX
    have hFa : a ≤ -F X := by dsimp [a, F, x, W] at *; linarith
    have hFs : a ^ 2 ≤ F X ^ 2 := by
      linarith [pow_le_pow_left₀ ha.le hFa 2, neg_sq (F X)]
    exact mem_filter.mpr ⟨hG hX, hFs⟩
  have hN : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  unfold avg at havg
  rw [card_range, div_le_iff₀ hN] at havg
  have hE := markov ((range n).powersetCard d) (fun X => F X ^ 2)
    (fun X _ => sq_nonneg _) (sq_pos_of_pos ha) havg
  have he : (E.card : ℝ) ≤ (c * x) * (n.choose d : ℝ) / a ^ 2 := hE
  have hGe : (G.card : ℝ) ≤ E.card := by exact_mod_cast card_le_card hsub
  have hmul := (le_div_iff₀ (sq_pos_of_pos ha)).1 (hGcard.trans (hGe.trans he))
  have hcancel : v * a ^ 2 ≤ c * x := by
    apply le_of_mul_le_mul_right _ hN
    convert hmul using 1
    ring
  have hxc : (x * (v * (c - 1) ^ 2)) * x ≤ c * x := by
    convert hcancel using 1
    dsimp [a]
    ring
  exact (le_div_iff₀ (mul_pos hv (sq_pos_of_pos (sub_pos.mpr hc)))).2
    (le_of_mul_le_mul_right hxc hx')


end Bounded45
