module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset
open scoped BigOperators

noncomputable section

variable {n : ℕ}

private theorem sum_pairs_of_symmetric (g : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    (∑ i, ∑ j with i < j, g i j) + (∑ i, ∑ j with i < j, g i j) =
      ∑ i, ∑ j, g i j := by
  classical
  have swap :
      (∑ i, ∑ j with j < i, g i j) = ∑ i, ∑ j with i < j, g i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm j i]
  nth_rw 1 [← swap]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_ge h.le]
  · simp [hdiag]
  · simp [h, not_lt_of_ge h.le]

/-- The unnormalized mass of the strictly ordered pairs of a centred score. -/
theorem payment_mass (v : Fin n → ℝ) (hcentre : ∑ i, v i = 0) :
    (∑ i, ∑ j with i < j, (v i - v j)^2) = (n : ℝ) * ∑ i, (v i)^2 := by
  classical
  have h := sum_pairs_of_symmetric (fun i j => (v i - v j)^2)
    (fun i j => by ring) (fun i => by simp)
  change _ = ∑ i, ∑ j, (v i - v j)^2 at h
  have expand : (∑ i, ∑ j, (v i - v j)^2) =
      (n : ℝ) * (∑ i, (v i)^2) + (n : ℝ) * (∑ i, (v i)^2) := by
    calc
      _ = ∑ i, ∑ j, ((v i)^2 + (v j)^2 - (2 * v i) * v j) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp [sum_sub_distrib, sum_add_distrib, ← mul_sum, hcentre]
  linarith

/-- The signed first moment of the two endpoint marginals. -/
theorem payment_moment (v : Fin n → ℝ) (hcentre : ∑ i, v i = 0) :
    (∑ i, ∑ j with i < j, (v i - v j)^2 * (v i + v j)) =
      (n : ℝ) * ∑ i, (v i)^3 := by
  classical
  have h := sum_pairs_of_symmetric (fun i j => (v i - v j)^2 * (v i + v j))
    (fun i j => by ring) (fun i => by simp)
  change _ = ∑ i, ∑ j, (v i - v j)^2 * (v i + v j) at h
  have expand : (∑ i, ∑ j, (v i - v j)^2 * (v i + v j)) =
      (n : ℝ) * (∑ i, (v i)^3) + (n : ℝ) * (∑ i, (v i)^3) := by
    calc
      _ = ∑ i, ∑ j, ((v i)^3 + (v j)^3 - (v i)^2 * v j - (v j)^2 * v i) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hcentre]
  linarith

def lowerMarginal (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j with i < j, (v i - v j)^2

def upperMarginal (v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i with i < j, (v i - v j)^2

theorem lowerMarginal_antitone (v : Fin n → ℝ) (hv : Monotone v) :
    Antitone (lowerMarginal v) := by
  classical
  intro i j hij
  unfold lowerMarginal
  calc
    _ ≤ ∑ k with j < k, (v i - v k)^2 := by
      apply sum_le_sum
      intro k hk
      have hjk := (mem_filter.mp hk).2
      have hab := hv hij
      have hbc := hv hjk.le
      have h := (sq_le_sq₀ (sub_nonneg.mpr hbc) (sub_nonneg.mpr (hab.trans hbc))).2
        (sub_le_sub_left hab (v k))
      convert h using 1 <;> ring
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact mem_filter.mpr ⟨mem_univ _, hij.trans_lt (mem_filter.mp hk).2⟩
      · intro k _ _
        exact sq_nonneg _

theorem upperMarginal_monotone (v : Fin n → ℝ) (hv : Monotone v) :
    Monotone (upperMarginal v) := by
  classical
  intro i j hij
  unfold upperMarginal
  calc
    _ ≤ ∑ k with k < i, (v k - v j)^2 := by
      apply sum_le_sum
      intro k hk
      have hki := (mem_filter.mp hk).2
      have hab := hv hki.le
      have hbc := hv hij
      have h := (sq_le_sq₀ (sub_nonneg.mpr hab) (sub_nonneg.mpr (hab.trans hbc))).2
        (sub_le_sub_right hbc (v k))
      convert h using 1 <;> ring
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans_le hij⟩
      · intro k _ _
        exact sq_nonneg _

/-- The pairing with the difference of the two endpoint marginals is the
sum of the cubed score gaps, before division by `r * n`. -/
theorem payment_gap (v : Fin n → ℝ) (hv : Monotone v) :
    (∑ i, v i * (upperMarginal v i - lowerMarginal v i)) =
      ∑ i, ∑ j with i < j, |v i - v j|^3 := by
  classical
  unfold upperMarginal lowerMarginal
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  have hswap : (∑ i, ∑ j with j < i, v i * (v j - v i)^2) =
      ∑ i, ∑ j with i < j, v j * (v i - v j)^2 := by
    simp only [sum_filter]
    exact sum_comm
  rw [hswap, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [abs_of_nonpos (sub_nonpos.mpr (hv (mem_filter.mp hj).2.le))]
  ring

/-- The endpoint payment identity, with score cubics still unnormalized. -/
theorem endpoint_payment (v : Fin n → ℝ) (hv : Monotone v)
    (hcentre : ∑ i, v i = 0) :
    (∑ i, v i * (upperMarginal v i / 3 - 2 * lowerMarginal v i / 3)) =
      (∑ i, ∑ j with i < j, |v i - v j|^3) / 2 -
        ((n : ℝ) * ∑ i, (v i)^3) / 6 := by
  classical
  have hcombo (i : Fin n) :
      v i * (upperMarginal v i / 3 - 2 * lowerMarginal v i / 3) =
        v i * (upperMarginal v i - lowerMarginal v i) / 2 -
          v i * (upperMarginal v i + lowerMarginal v i) / 6 := by ring
  have hs : (∑ i, v i * (upperMarginal v i + lowerMarginal v i)) =
      (n : ℝ) * ∑ i, (v i)^3 := by
    rw [← payment_moment v hcentre]
    unfold upperMarginal lowerMarginal
    simp only [mul_add, sum_add_distrib, mul_sum]
    have hswap : (∑ i, ∑ j with j < i, v i * (v j - v i)^2) =
        ∑ i, ∑ j with i < j, v j * (v i - v j)^2 := by
      simp only [sum_filter]
      exact sum_comm
    rw [hswap]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp only [hcombo, sum_sub_distrib, ← sum_div, payment_gap v hv, hs]

/-- A pointwise bound for the two marginals before division by r times n.
After normalization this is vᵢ²/r + 1/n when the score norm is one. -/
theorem endpoint_marginal_bounds (v : Fin n → ℝ) (i : Fin n)
    (hcentre : ∑ j, v j = 0) :
    0 ≤ lowerMarginal v i ∧ 0 ≤ upperMarginal v i ∧
      lowerMarginal v i ≤ n * (v i)^2 + ∑ j, (v j)^2 ∧
      upperMarginal v i ≤ n * (v i)^2 + ∑ j, (v j)^2 := by
  classical
  have hfull : (∑ j, (v i - v j)^2) = n * (v i)^2 + ∑ j, (v j)^2 := by
    calc
      _ = ∑ j, ((v i)^2 + (v j)^2 - (2 * v i) * v j) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp [sum_sub_distrib, sum_add_distrib, ← mul_sum, hcentre]
  rw [← hfull]
  unfold lowerMarginal upperMarginal
  refine ⟨sum_nonneg (fun j _ => sq_nonneg _), sum_nonneg (fun j _ => sq_nonneg _), ?_, ?_⟩
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => sq_nonneg _
  · calc
      _ = ∑ j with j < i, (v i - v j)^2 := by
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => sq_nonneg _

/-- An upper bound on a probability weight gives a centered square-norm
bound without a term depending on the number of occupied cells. -/
theorem centered_payment_norm_le (w : Fin n → ℝ) (T : ℝ) (hn : 0 < n)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) (hcap : ∀ i, w i ≤ T) :
    (∑ i, (w i - 1 / (n : ℝ))^2) ≤ T := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcenter :
      (∑ i, (w i - 1 / (n : ℝ))^2) = (∑ i, (w i)^2) - 1 / (n : ℝ) := by
    calc
      _ = ∑ i, ((w i)^2 - (2 / (n : ℝ)) * w i + (1 / (n : ℝ))^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hmass, mul_one,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  calc
    _ ≤ ∑ i, (w i)^2 := by rw [hcenter]; exact sub_le_self _ (by positivity)
    _ ≤ ∑ i, T * w i := sum_le_sum fun i _ => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hcap i) (hw i)
    _ = T := by rw [← mul_sum, hmass, mul_one]

/-- The endpoint weights are constant on every level set of a monotone
score, in particular on each cell used in the end operations. -/
theorem endpoint_marginals_constant_on_levels (v : Fin n → ℝ) (hv : Monotone v) :
    ∀ i j, v i = v j → lowerMarginal v i = lowerMarginal v j ∧
      upperMarginal v i = upperMarginal v j := by
  classical
  have hl (i : Fin n) : (∑ k with v i < v k, (v i - v k)^2) = lowerMarginal v i := by
    unfold lowerMarginal
    apply sum_subset
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge ?_⟩
      intro h
      exact (not_lt_of_ge (hv h)) (mem_filter.mp hk).2
    · intro k hk hn
      have he := le_antisymm (hv (mem_filter.mp hk).2.le)
        (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨mem_univ _, hh⟩))
      rw [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hu (i : Fin n) : (∑ k with v k < v i, (v k - v i)^2) = upperMarginal v i := by
    unfold upperMarginal
    apply sum_subset
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge ?_⟩
      intro h
      exact (not_lt_of_ge (hv h)) (mem_filter.mp hk).2
    · intro k hk hn
      have he := le_antisymm (hv (mem_filter.mp hk).2.le)
        (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨mem_univ _, hh⟩))
      rw [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  intro i j hij
  exact ⟨by rw [← hl i, ← hl j, hij], by rw [← hu i, ← hu j, hij]⟩

/-- The normalized endpoint weights satisfy the centered dual-norm bounds
needed to spend both weights in §19.10. When n = r times d, the remainder
r/n is exactly 1/d. -/
theorem endpoint_payment_centered_norm (v : Fin n → ℝ) (r b : ℝ)
    (hr : 0 < r) (hn : 0 < n) (hb : 0 ≤ b) (hv : ∀ i, |v i| ≤ b)
    (hcentre : ∑ j, v j = 0) (hunit : ∑ j, (v j)^2 = r) :
    let lower i := lowerMarginal v i / (r * n)
    let upper i := upperMarginal v i / (r * n)
    r * (∑ i, (lower i - 1 / (n : ℝ))^2) ≤ b^2 + r / n ∧
      r * (∑ i, (upper i - 1 / (n : ℝ))^2) ≤ b^2 + r / n := by
  classical
  let lower i := lowerMarginal v i / (r * n)
  let upper i := upperMarginal v i / (r * n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < r * (n : ℝ) := mul_pos hr hn'
  have hl : ∑ i, lower i = 1 := by
    unfold lower lowerMarginal
    rw [← sum_div, payment_mass v hcentre, hunit, mul_comm (n : ℝ), div_self hden.ne']
  have hu : ∑ i, upper i = 1 := by
    unfold upper upperMarginal
    rw [← sum_div]
    simp only [sum_filter]
    rw [sum_comm]
    change (∑ i, ∑ j, if i < j then (v i - v j)^2 else 0) / (r * n) = 1
    simp only [← sum_filter]
    rw [payment_mass v hcentre, hunit, mul_comm (n : ℝ), div_self hden.ne']
  have hcap (i : Fin n) (t : ℝ) (ht : t ≤ n * (v i)^2 + ∑ j, (v j)^2) :
      t / (r * n) ≤ b^2 / r + 1 / (n : ℝ) := by
    apply (div_le_iff₀ hden).2
    rw [hunit] at ht
    have hvi : (v i)^2 ≤ b^2 := by
      rw [← sq_abs (v i)]
      exact (sq_le_sq₀ (abs_nonneg _) hb).2 (hv i)
    calc
      _ ≤ (n : ℝ) * b^2 + r := ht.trans
        (add_le_add (mul_le_mul_of_nonneg_left hvi hn'.le) le_rfl)
      _ = _ := by field_simp
  have hbound (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
      (hc : ∀ i, w i ≤ b^2 / r + 1 / (n : ℝ)) :
      r * (∑ i, (w i - 1 / (n : ℝ))^2) ≤ b^2 + r / n := by
    calc
      _ ≤ r * (b^2 / r + 1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (centered_payment_norm_le w _ hn hw hm hc) hr.le
      _ = _ := by field_simp
  exact ⟨hbound lower (fun i => div_nonneg (endpoint_marginal_bounds v i hcentre).1 hden.le)
      hl (fun i => hcap i _ (endpoint_marginal_bounds v i hcentre).2.2.1),
    hbound upper (fun i => div_nonneg (endpoint_marginal_bounds v i hcentre).2.1 hden.le)
      hu (fun i => hcap i _ (endpoint_marginal_bounds v i hcentre).2.2.2)⟩

end

end Location
