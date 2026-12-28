module

public import FixedProof.ScoreGapEstimate
public import FixedProof.PinnedMoment
public import FixedProof.PrescribedComparison

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m : ℕ}

/-- the mean of `c` over a set of labels -/
noncomputable def mu {n : ℕ} (c : Fin n → ℝ) (X : Finset (Fin n)) : ℝ := (∑ x ∈ X, c x) / X.card

/-- the recentred score of the free labels of a row `X` -/
noncomputable def freeY {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (H R X : Finset (Fin n)) : ℝ :=
  (∑ x ∈ X ∩ inside n m, (c x - mu c (inside n m \ H)) + ∑ x ∈ (X ∩ (inside n m)ᶜ) \ R, (c x - mu c ((inside n m)ᶜ \ R))) / √m

theorem mu_hole {c : Fin n → ℝ} {I H : Finset (Fin n)} (hc : lin c I = 0) (hH : H ⊆ I) : mu c (I \ H) = -lin c H / (I \ H).card := by
  unfold mu lin at *
  rw [sum_sdiff_eq_sub hH, hc, zero_sub]

/-- the difference of the scores in terms of the designated totals -/
theorem score_gap {c : Fin n → ℝ} (hc : Centred m c) (hm : 0 < m) {Hs Rs Xs : Finset (Fin n)} (hH : Hs ⊆ inside n m) (hR : Rs ⊆ (inside n m)ᶜ)
    (hXH : Disjoint Xs Hs) (hX : Disjoint Xs Rs ∨ Rs ⊆ Xs) :
    |lin c Xs - √m * freeY m c Hs Rs Xs| ≤ |lin c Hs| + |lin c Rs| := by
  have k1 : (Xs ∩ inside n m).card ≤ (inside n m \ Hs).card := card_le_card fun x hx => by
    rw [mem_inter] at hx; exact mem_sdiff.mpr ⟨hx.2, disjoint_left.mp hXH hx.1⟩
  have k2 : ((Xs ∩ (inside n m)ᶜ) \ Rs).card ≤ ((inside n m)ᶜ \ Rs).card := card_le_card fun x hx => by
    simp only [mem_sdiff, mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  unfold freeY
  rw [mul_div_cancel₀ _ P0.ne', mu_hole hc.1 hH, mu_hole hc.2 hR]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : lin c Xs = ∑ x ∈ Xs ∩ inside n m, c x + ∑ x ∈ (Xs ∩ (inside n m)ᶜ) \ Rs, c x + lin c (Xs ∩ Rs) := by
    have hR' : ∀ x ∈ Rs, x ∉ inside n m := fun x hx => mem_compl.mp (hR hx)
    have d : Xs = (Xs ∩ inside n m ∪ (Xs ∩ (inside n m)ᶜ) \ Rs) ∪ Xs ∩ Rs := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_compl]
      by_cases h1 : x ∈ inside n m <;> by_cases h2 : x ∈ Rs <;> simp [h1, h2]
    have d1 : Disjoint (Xs ∩ inside n m) ((Xs ∩ (inside n m)ᶜ) \ Rs) := disjoint_left.mpr fun x h h' => by
      simp only [mem_inter, mem_sdiff, mem_compl] at h h'; exact h'.1.2 h.2
    have d2 : Disjoint (Xs ∩ inside n m ∪ (Xs ∩ (inside n m)ᶜ) \ Rs) (Xs ∩ Rs) := disjoint_left.mpr fun x h h' => by
      simp only [mem_union, mem_inter, mem_sdiff, mem_compl] at h h'
      rcases h with h | h
      · exact hR' x h'.2 h.2
      · exact h.2 h'.2
    unfold lin; conv_lhs => rw [d]
    rw [sum_union d2, sum_union d1]
  set a := lin c Hs; set b := lin c Rs
  set p := ((Xs ∩ inside n m).card : ℝ); set q := (((Xs ∩ (inside n m)ᶜ) \ Rs).card : ℝ)
  set P := ((inside n m \ Hs).card : ℝ); set Q := (((inside n m)ᶜ \ Rs).card : ℝ)
  have pP : p ≤ P := by simp only [p, P]; exact_mod_cast k1
  have qQ : q ≤ Q := by simp only [q, Q]; exact_mod_cast k2
  have f1 : |p * (-a / P)| ≤ |a| := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ P by positivity) with h | h
    · rw [← h]; simp
    · rw [abs_mul, abs_div, abs_neg, abs_of_pos h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p)]
      rw [mul_div_assoc', div_le_iff₀ h]; nlinarith [abs_nonneg a]
  have f2 : |q * (-b / Q) + lin c (Xs ∩ Rs)| ≤ |b| := by
    have q0 : (0 : ℝ) ≤ q := by positivity
    rcases hX with h | h
    · rw [disjoint_iff_inter_eq_empty.mp h]
      simp only [lin, sum_empty, add_zero]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ Q by positivity) with h | h
      · rw [← h]; simp
      · rw [abs_mul, abs_div, abs_neg, abs_of_pos h, abs_of_nonneg q0, mul_div_assoc', div_le_iff₀ h]; nlinarith [abs_nonneg b]
    · rw [inter_eq_right.mpr h]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ Q by positivity) with h | h
      · rw [← h]; simp; exact le_rfl
      · have : q * (-b / Q) + b = (1 - q / Q) * b := by field_simp; ring
        rw [this, abs_mul]
        have t1 : 0 ≤ 1 - q / Q := by rw [sub_nonneg, div_le_one h]; exact qQ
        have t2 : 1 - q / Q ≤ 1 := by have : 0 ≤ q / Q := by positivity
                                      linarith
        rw [abs_of_nonneg t1]; nlinarith [abs_nonneg b]
  rw [e1]
  have : ∑ x ∈ Xs ∩ inside n m, c x + ∑ x ∈ (Xs ∩ (inside n m)ᶜ) \ Rs, c x + lin c (Xs ∩ Rs) -
      (∑ x ∈ Xs ∩ inside n m, c x - p * (-a / P) + (∑ x ∈ (Xs ∩ (inside n m)ᶜ) \ Rs, c x - q * (-b / Q))) = p * (-a / P) + (q * (-b / Q) + lin c (Xs ∩ Rs)) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add f1 f2)


end Last.Signs
