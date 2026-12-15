module

public import Brualdi.Feedback

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- Before averaging over columns, the girth bound controls the sum of
squares of the total incident degrees. -/
theorem girth_degree_bound (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) → g ≤ n) :
    g * (∑ x, ((P x).card + (N x).card) ^ 2) ≤
      4 * r * (∑ x, ((P x).card + (N x).card)) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hb := fractional_feedback_bound hr hc P N (fun _ _ => (g : ℝ)⁻¹)
    (fun _ _ _ => by positivity) (by
      intro n v hn hv hi ha
      have hgn : (g : ℝ) ≤ n := by exact_mod_cast hcycle n v hn hv hi ha
      simpa [div_eq_mul_inv] using (one_le_div hg').2 hgn)
  have hD : imbalance P N = 0 := by simp [imbalance, hrow, hcol]
  have hL : totalLength P N (fun _ _ => (g : ℝ)⁻¹) =
      ((∑ x, ((P x).card + (N x).card) : ℕ) : ℝ) * (g : ℝ)⁻¹ := by
    simp [totalLength, Finset.sum_mul, add_mul]
  have hs : (∑ x, (((P x).card : ℝ) + (N x).card) ^ 2) =
      2 * (∑ x, (((P x).card : ℝ) ^ 2 + ((N x).card : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hcol x]
    ring
  rw [hL, hD, add_zero, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hg'] at hb
  have hh := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← mul_assoc, ← hs, mul_comm _ (g : ℝ), ← mul_assoc, ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num] at hh
  exact_mod_cast hh

/-- In a balanced bipartite digraph with no directed cycle shorter than g,
the product of g and the arc count is at most four times the part-size product.
The bound is attained on uniform blow-ups of directed even cycles. -/
theorem directed_girth_bound (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) → g ≤ n) :
    g * (∑ x, ((P x).card + (N x).card)) ≤ 4 * r * c := by
  let d := fun x => (P x).card + (N x).card
  let e := ∑ x, d x
  change g * e ≤ 4 * r * c
  by_cases he : e = 0
  · simp [he]
  have hcs : e ^ 2 ≤ c * ∑ x, d x ^ 2 := by
    simpa [e] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero he)
  calc
    g * e * e = g * e ^ 2 := by ring
    _ ≤ g * (c * ∑ x, d x ^ 2) := Nat.mul_le_mul_left g hcs
    _ = c * (g * ∑ x, d x ^ 2) := by ring
    _ ≤ c * (4 * r * e) :=
      Nat.mul_le_mul_left c (girth_degree_bound hr hc P N hrow hcol g hg hcycle)
    _ = 4 * r * c * e := by ring

/-- A balanced graph with an arc has a simple cycle witnessing the girth bound. -/
theorem short_cycle_exists (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (he : 0 < ∑ x, ((P x).card + (N x).card)) :
    ∃ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
      (∀ k < n, Arc P N (v k) (v (k + 1))) ∧
      n * (∑ x, ((P x).card + (N x).card)) ≤ 4 * r * c := by
  let e := ∑ x, ((P x).card + (N x).card)
  let g := 4 * r * c / e + 1
  by_contra h
  have hge : g * e ≤ 4 * r * c := by
    apply directed_girth_bound hr hc P N hrow hcol g (Nat.succ_pos _)
    intro n v hn hv hi ha
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    exact fun hng => h ⟨n, v, hn, hv, hi, ha, (Nat.le_div_iff_mul_le he).mp hng⟩
  exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le he).mpr hge)

end BipartiteFeedback
