module

public import KKT.Base

@[expose] public section

/-!
# Algebra for Kato–Kosuda–Tokushige Conjecture 2

We write m = r − 1. In the cumulative elementary symmetric function we sum
directly over subsets of size at most the indicated order, including ∅.
We count omissions to handle product one without a limit.
-/

noncomputable section

namespace KKT
open Finset

/-- KKT (5). -/
def s (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin (m+1)) := P (m+1) (x i) - 1

/-- KKT (6), with the terms of orders 0 through k combined. -/
def f (m : ℕ) (x : Fin (m+1) → ℝ) (k : ℕ) :=
  ∑ t ∈ (univ : Finset (Fin (m+1))).powerset with t.card ≤ k, ∏ i ∈ t, s m x i

/-- KKT (7). -/
def F (m : ℕ) (x : Fin (m+1) → ℝ) :=
  ∑ j ∈ range m, (∏ i, x i) ^ j * f m x (m - 1 - j)

/-- KKT (8), denoted by G in the original paper. -/
def B (m : ℕ) (x : Fin (m+1) → ℝ) := ∏ i, P m (x i)

private lemma s_mul (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    s m x i = x i * P m (x i) := by
  simp only [s, P, sum_range_succ', pow_zero, add_sub_cancel_right, mul_sum, pow_succ']

/-- Explicit comparison with the exponents in (5). -/
theorem s_eq_sum (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    s m x i = ∑ j ∈ range m, (x i) ^ (j+1) := by
  simp only [s_mul, P, mul_sum, pow_succ']

/-- Group by cardinality to recover exactly (6). -/
theorem f_eq_sum (m : ℕ) (x : Fin (m+1) → ℝ) (k : ℕ) :
    f m x k = ∑ j ∈ range (k+1), ∑ t ∈ powersetCard j univ, ∏ i ∈ t, s m x i := by
  simp only [powersetCard_eq_filter]
  symm
  simpa only [mem_range, Nat.lt_succ_iff, f] using
    (sum_fiberwise_eq_sum_filter (univ : Finset (Fin (m+1))).powerset (range (k+1))
      Finset.card (fun t => ∏ i ∈ t, s m x i))

private lemma s_add_one (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    s m x i + 1 = P (m+1) (x i) := sub_add_cancel _ _

private lemma P_expansion (m : ℕ) (x : Fin (m+1) → ℝ) (u : Finset (Fin (m+1))) :
    (∏ i ∈ u, P (m+1) (x i)) = ∑ t ∈ u.powerset, ∏ i ∈ t, s m x i := by
  simpa only [s_add_one] using (prod_add_one (f := s m x) u)

private lemma F_expansion (m : ℕ) (x : Fin (m+1) → ℝ) :
    F m x = ∑ t ∈ (univ : Finset (Fin (m+1))).powerset,
      (∏ i ∈ t, s m x i) * P (m - t.card) (∏ i, x i) := by
  unfold F f
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_zero, ← sum_filter]
  have he : (range m).filter (fun j => t.card ≤ m - 1 - j) = range (m - t.card) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [he, ← sum_mul, mul_comm]
  rfl

/-- An identity that remains useful even at a = 1. -/
private lemma full_expansion (m : ℕ) (x : Fin (m+1) → ℝ) :
    (∏ i, x i) * (F m x - B m x) + (∏ i, P (m+1) (x i)) =
      ∑ t ∈ (univ : Finset (Fin (m+1))).powerset,
        (∏ i ∈ t, s m x i) * P (m + 1 - t.card) (∏ i, x i) := by
  let u : Finset (Fin (m+1)) := univ
  let a := ∏ i, x i
  let w := fun t : Finset (Fin (m+1)) => ∏ i ∈ t, s m x i
  have hw : w u = a * B m x := by simp only [w, u, s_mul, prod_mul_distrib, a, B]
  rw [mul_sub, F_expansion, P_expansion, mul_sum, ← hw]
  change (∑ t ∈ u.powerset, a * (w t * P (m - t.card) a)) - w u +
    (∑ t ∈ u.powerset, w t) = ∑ t ∈ u.powerset, w t * P (m+1-t.card) a
  rw [sub_add_eq_add_sub, ← sum_add_distrib]
  rw [← sum_erase_add _ _ (mem_powerset_self u),
    ← sum_erase_add u.powerset (fun t => w t * P (m+1-t.card) a) (mem_powerset_self u)]
  have hc : u.card = m+1 := by simp [u]
  rw [hc, Nat.sub_self, Nat.sub_eq_zero_of_le (Nat.le_succ m), show P 0 a = 0 by simp [P]]
  simp only [mul_zero, zero_add, add_sub_cancel_right, add_zero]
  refine sum_congr rfl fun t ht => ?_
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_powerset.mp (mem_of_mem_erase ht), ne_of_mem_erase ht⟩)
  rw [hc] at hlt
  rw [show m + 1 - t.card = (m - t.card) + 1 by omega]
  have hP (n : ℕ) : P (n+1) a = a * P n a + 1 := by
    simp only [P, sum_range_succ', pow_zero, mul_sum, pow_succ']
  rw [hP]
  ring

theorem poly_id (m : ℕ) (_hm : 2 ≤ m) (x : Fin (m+1) → ℝ) :
    (∏ i, x i) * (1 - ∏ i, x i) * (F m x - B m x) =
    (∏ i, x i) * (∏ i, P (m+1) (x i)) - ∏ i, (P (m+1) (x i) - (1 - ∏ j, x j)) := by
  let a := ∏ i, x i
  let u : Finset (Fin (m+1)) := univ
  have e : (1 - a) * (a * (F m x - B m x) + (∏ i, P (m+1) (x i))) =
      (∏ i, P (m+1) (x i)) - ∏ i, (P (m+1) (x i) - (1 - a)) := by
    have hadd (i) : P (m+1) (x i) - (1 - a) = s m x i + a := by unfold s; ring
    simp_rw [hadd]
    rw [show a * (F m x - B m x) + (∏ i, P (m+1) (x i)) = _ from full_expansion m x,
      P_expansion, prod_add, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [prod_const, card_sdiff_of_subset (mem_powerset.mp ht), card_univ, Fintype.card_fin]
    have hgeom : P (m+1-t.card) a * (1 - a) = 1 - a ^ (m+1-t.card) :=
      geom_sum_mul_neg _ _
    change (1 - a) * (_ * P _ a) = _
    linear_combination (∏ i ∈ t, s m x i) * hgeom
  unfold a at e
  linear_combination e

private lemma omitted_expansion (m : ℕ) (x : Fin (m+1) → ℝ) :
    (∑ k : Fin (m+1), ∏ i ∈ univ.erase k, P (m+1) (x i)) =
      ∑ t ∈ (univ : Finset (Fin (m+1))).powerset,
        (∏ i ∈ t, s m x i) * P (m + 1 - t.card) 1 := by
  let u : Finset (Fin (m+1)) := univ
  have omitEq (k : Fin (m+1)) : (univ.erase k).powerset =
      u.powerset.filter (fun t => k ∉ t) := by
    ext t
    simp only [u, mem_filter, mem_powerset, subset_erase]
  simp_rw [P_expansion, omitEq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter]
  have he : univ.filter (fun k => k ∉ t) = u \ t := by ext k; simp [u]
  rw [he, sum_const, card_sdiff_of_subset (mem_powerset.mp ht)]
  simp only [card_univ, Fintype.card_fin, P, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  ring

theorem poly_one (m : ℕ) (_hm : 2 ≤ m) (x : Fin (m+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ha : ∏ i, x i = 1) :
    F m x - B m x = (∏ i, P (m+1) (x i)) * ((∑ i, 1 / P (m+1) (x i)) - 1) := by
  have e := full_expansion m x
  rw [ha, one_mul, ← omitted_expansion] at e
  rw [mul_sub, mul_one, eq_sub_iff_add_eq, e, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hp : 0 < P (m+1) (x k) := by
    have hk := hx k
    rw [← s_add_one, s_mul]
    unfold P
    positivity
  rw [← prod_erase_mul _ _ (mem_univ k)]
  field_simp

theorem poly_zero (m : ℕ) (_hm : 2 ≤ m) (x : Fin (m+1) → ℝ)
    (k : Fin (m+1)) (hk : x k = 0) :
    F m x - B m x = (∏ i ∈ univ.erase k, P (m+1) (x i)) -
      (1 + ∏ i ∈ univ.erase k, x i) * (∏ i ∈ univ.erase k, P m (x i)) := by
  let u := univ.erase k
  have hu : u.card = m := by simp [u]
  have ha : ∏ i, x i = 0 := prod_eq_zero (mem_univ k) hk
  have hs : s m x k = 0 := by rw [s_mul, hk, zero_mul]
  have hp : P m (x k) = 1 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    simp [hk, hn, P, sum_range_succ']
  have hb : B m x = ∏ i ∈ u, P m (x i) :=
    (prod_erase univ (f := fun i => P m (x i)) hp).symm
  have hf : F m x = ∑ t ∈ u.powerset.erase u, ∏ i ∈ t, s m x i := by
    rw [F_expansion, ha]
    have hsub : u.powerset.erase u ⊆ (univ : Finset (Fin (m+1))).powerset :=
      fun t _ => mem_powerset.mpr (subset_univ t)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun t ht => ?_
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_of_mem_erase ht), ne_of_mem_erase ht⟩)
      rw [hu] at hlt
      rw [show m - t.card = (m - t.card - 1)+1 by omega]
      simp [P, sum_range_succ']
    · intro t ht hn
      by_cases hkt : k ∈ t
      · rw [prod_eq_zero hkt hs, zero_mul]
      have he : t = u := by
        by_contra hn'
        exact hn (mem_erase.mpr ⟨hn', mem_powerset.mpr (subset_erase.mpr ⟨subset_univ _, hkt⟩)⟩)
      simp [he, hu, P]
  rw [hf, hb, P_expansion, ← sum_erase_add _ _ (mem_powerset_self u)]
  have hw : (∏ i ∈ u, s m x i) = (∏ i ∈ u, x i) * (∏ i ∈ u, P m (x i)) := by
    simp only [s_mul, prod_mul_distrib]
  rw [hw]
  change _ = _ - (1 + ∏ i ∈ u, x i) * (∏ i ∈ u, P m (x i))
  ring

end KKT
