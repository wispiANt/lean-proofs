module

public import Brualdi.Girth
public import Brualdi.Extract

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- A balanced orientation of density strictly above one half contains a
directed four-cycle or a directed six-cycle. -/
theorem four_or_six_cycle (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (hdis : ∀ x, Disjoint (P x) (N x))
    (hdense : r * c < 2 * ∑ x, ((P x).card + (N x).card)) :
    ∃ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      (n = 4 ∨ n = 6) ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
      (∀ t < n, Arc P N (v t) (v (t + 1))) := by
  obtain ⟨n, v, hn, hv, hi, ha, hne⟩ :=
    short_cycle_exists hr hc P N hrow hcol (by omega)
  obtain ⟨k, _, _, hk, hk', _⟩ := extract_cycle P N hdis n v hn hv hi ha
  have hn8 : n < 8 := by
    by_contra! h
    have hh := (Nat.mul_le_mul_right _ h).trans hne
    rw [mul_assoc 4] at hh
    omega
  exact ⟨n, v, by omega, hv, hi, ha⟩

/-- The deficit in the girth bound controls the sum of squares of
centered total column degrees, with denominators cleared. -/
theorem girth_variance_bound (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) → g ≤ n) :
    let d := fun x => (P x).card + (N x).card
    let e := ∑ x, d x
    (g : ℤ) * (∑ x, ((c : ℤ) * d x - e) ^ 2) ≤
      (c : ℤ) * e * (4 * r * c - (g : ℤ) * e) := by
  intro d e
  have hsq : (g : ℤ) * (∑ x, (d x : ℤ) ^ 2) ≤ 4 * (r : ℤ) * e := by
    exact_mod_cast girth_degree_bound hr hc P N hrow hcol g hg hcycle
  have he : (∑ x, (d x : ℤ)) = (e : ℤ) := by simp [e]
  have hvar : (∑ x, ((c : ℤ) * d x - e) ^ 2) =
      (c : ℤ) ^ 2 * (∑ x, (d x : ℤ) ^ 2) - c * (e : ℤ) ^ 2 := by
    calc
      _ = ∑ x, ((c : ℤ) ^ 2 * (d x : ℤ) ^ 2 -
            2 * c * e * (d x : ℤ) + (e : ℤ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, he, Finset.sum_const,
          nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
  rw [hvar]
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (c : ℤ))]

/-- Equality forces every column to have exactly the average degree. -/
theorem girth_equality_regular (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) → g ≤ n)
    (heq : g * (∑ x, ((P x).card + (N x).card)) = 4 * r * c) :
    ∀ x, c * ((P x).card + (N x).card) =
      ∑ y, ((P y).card + (N y).card) := by
  let d := fun x => (P x).card + (N x).card
  let e := ∑ x, d x
  have he : (g : ℤ) * e = 4 * (r : ℤ) * c := by exact_mod_cast heq
  have hvar := girth_variance_bound hr hc P N hrow hcol g hg hcycle
  change (g : ℤ) * (∑ x, ((c : ℤ) * d x - e) ^ 2) ≤
    (c : ℤ) * e * (4 * r * c - (g : ℤ) * e) at hvar
  rw [he, sub_self, mul_zero] at hvar
  intro x
  have hs : ((c : ℤ) * d x - e) ^ 2 ≤ ∑ y, ((c : ℤ) * d y - e) ^ 2 :=
    Finset.single_le_sum (f := fun y => ((c : ℤ) * d y - e) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h0 : (g : ℤ) * ((c : ℤ) * d x - e) ^ 2 ≤ 0 :=
    (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℤ) ≤ g)).trans hvar
  have hx : (c : ℤ) * d x - e = 0 := by
    by_contra h
    exact (not_lt.mpr h0) (mul_pos (by positivity) (sq_pos_of_ne_zero h))
  exact_mod_cast sub_eq_zero.mp hx

end BipartiteFeedback
