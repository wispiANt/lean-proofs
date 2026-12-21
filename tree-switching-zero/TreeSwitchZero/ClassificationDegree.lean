module

public import TreeSwitchZero.ClassificationEnergy

@[expose] public section


/-! The norm of x²(x²−1) eliminates degrees ≥ 4. The pointwise estimate
and AM–GM imply a strict mean square exceeding 5/4 away from 0 and ±1.
Integrality of the second moment then gives the degree cutoff. -/
namespace TreeSwitchZero.Classification
open Polynomial Finset
open scoped Classical

private theorem auxiliary (y : ℝ) (hy : 0 ≤ y) :
    760000 * |y * (y - 1)| ≤ (4*y + 10)^5 := by
  rw [← abs_of_pos (show (0:ℝ) < 760000 by norm_num), ← abs_mul, abs_le]
  constructor
  · linarith only [sq_nonneg (3*y-1), hy, sq_nonneg y, pow_nonneg hy 3, pow_nonneg hy 4,
      pow_nonneg hy 5]
  · have aux : 0 ≤ y * (y - 5/2)^2 * (1024*y^2 + 17920*y + 147200) := by positivity
    linarith only [aux, hy, sq_nonneg y]

private theorem test (x : ℝ) :
    (760000 / 759375) * (|0 - x|^2 * |1 - x| * |-1 - x|) ≤ ((4*x^2+10)/15)^5 := by
  have e : |0 - x|^2 * |1 - x| * |-1 - x| = |x^2*(x^2-1)| := by
    rw [← abs_pow, ← abs_mul, ← abs_mul]
    congr 1
    ring
  rw [e]
  linarith only [auxiliary (x^2) (sq_nonneg x)]

theorem mean_bound (s : Finset ℝ) (hs : s.Nonempty) (v : ℝ → ℝ)
    (hn : ∀ x ∈ s, 0 ≤ v x) (hp : 1 < ∏ x ∈ s, v x) :
    (s.card : ℝ) < ∑ x ∈ s, v x := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) v
    (fun _ _ => le_rfl.trans zero_le_one) (by simpa using hc) hn
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have lt := (Real.one_lt_rpow hp (inv_pos.mpr hc)).trans_le h
  simpa using (lt_div_iff₀ hc).mp lt

variable {f : ℚ[X]} (h : RealBlock f)
include h

theorem RealBlock.card_eq : (conjugates f).card = f.natDegree := by
  have nd : (f.map (algebraMap ℚ ℝ)).roots.Nodup := nodup_roots h.irreducible.separable.map
  rw [conjugates, Multiset.toFinset_card_eq_card_iff_nodup.mpr nd,
    ← h.2.natDegree_eq_card_roots, h.monic.natDegree_map]

theorem RealBlock.no_integer (hd : 2 ≤ f.natDegree) (a : ℤ) :
    (a : ℝ) ∉ conjugates f := by
  intro ha
  have eq := h.eq_minpoly ha
  have e : (a : ℝ) = algebraMap ℚ ℝ (a : ℚ) := by simp
  rw [e, minpoly.eq_X_sub_C] at eq
  rw [eq, natDegree_X_sub_C] at hd
  omega

theorem RealBlock.mean_square (hd : 2 ≤ f.natDegree) :
    5 * (f.natDegree : ℝ) < 4 * energy f := by
  let s := conjugates f
  let v := fun x : ℝ => (4*x^2+10)/15
  have sp : 0 < s.card := by rw [show s = _ from rfl, h.card_eq]; omega
  have hp : 1 < ∏ x ∈ s, v x := by
    have aux (a : ℤ) : 1 ≤ ∏ x ∈ s, |(a : ℝ) - x| := h.norm_bound a (h.no_integer hd a)
    have h0 := aux 0
    have h1 := aux 1
    have h2 := aux (-1)
    norm_num at h0 h1 h2
    have hn : 1 ≤ ∏ x ∈ s, (|0 - x|^2 * |1 - x| * |-1 - x|) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow]
      apply one_le_mul_of_one_le_of_one_le _ h2
      apply one_le_mul_of_one_le_of_one_le _ h1
      apply one_le_pow₀
      simpa using h0
    have hlt : 1 < (∏ x ∈ s, v x)^5 := by
      rw [← prod_pow]
      refine lt_of_lt_of_le ?_ (prod_le_prod₀ (fun i _ => ?_) (fun i _ => test i))
      · rw [prod_mul_distrib, prod_const]
        exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 760000/759375) sp.ne').trans_le
          (le_mul_of_one_le_right (by positivity) hn)
      · positivity
    exact lt_of_not_ge (fun he => hlt.not_ge (pow_le_one₀
      (prod_nonneg fun i _ => by unfold v; positivity) he))
  have m := mean_bound s (card_pos.mp sp) v (fun i _ => by unfold v; positivity) hp
  simp only [v, s, ← sum_div, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    h.card_eq] at m
  unfold energy
  linarith

theorem RealBlock.degree_le_three (he : energy f < 6) : f.natDegree ≤ 3 := by
  by_contra! hd
  have hm := h.mean_square (by omega)
  obtain ⟨k,hk⟩ := h.energy_int
  rw [hk] at hm he
  have h₁ : k < 6 := by exact_mod_cast he
  have h₂ : 5 * (f.natDegree : ℤ) < 4 * k := by exact_mod_cast hm
  omega

end TreeSwitchZero.Classification
