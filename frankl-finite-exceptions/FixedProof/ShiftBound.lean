module

public import FixedProof.ActualLinearShift

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

private theorem mean_abs {α : Type*} (G : Finset α) (hG : G.Nonempty)
    (c : α → ℝ) {A : ℝ} (bound : ∀ x ∈ G, |c x| ≤ A) :
    |mean G c| ≤ A := by
  have pos : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG
  rw [mean, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans_eq (by simp [mul_comm]))

private theorem correction_bound {M d h A : ℝ} (hM : 2 ≤ M)
    (hd₀ : 0 ≤ d) (hd : d ≤ A * h * M) (A₀ : 0 ≤ A) (h₀ : 0 ≤ h) :
    0 ≤ d / (M - 1) ∧ d / (M - 1) ≤ 2 * A * h := by
  have pos : 0 < M - 1 := by linarith
  refine ⟨div_nonneg hd₀ pos.le, (div_le_iff₀ pos).mpr ?_⟩
  nlinarith only [hd, mul_nonneg (mul_nonneg A₀ h₀) (show 0 ≤ M - 2 by linarith)]

/-- The signed linear-shift error at a cut with the scale hypotheses
of composition. The error is O(h), hence also O(h + 1/m). -/
theorem pinned_shift_bound (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hG₀ : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) {h A : ℝ}
    (h₀ : 0 ≤ h) (A₀ : 0 ≤ A) (bound : ∀ x, |c x| ≤ A)
    (insideScale : (t : ℝ) ≤ A * h * m)
    (outsideScale : (t : ℝ) + u ≤ A * h * ((n - m : ℕ) : ℝ)) :
    |(∑ i ∈ range r, dmean n m t u (pin p m G)
      (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) +
        signedMean p G c| ≤ 2 * A ^ 2 * h := by
  rw [total_pinned_score p s ht rep hrep two hG hG₀ centre]
  have cb := mean_abs G hG₀ c (fun x _ => bound x)
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have m₂ : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by have := s.hm; omega)
  have N₂ : (2 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ n - m by have := s.mn; omega)
  cases p
  · obtain ⟨nonneg, upper⟩ := correction_bound m₂ (by linarith : 0 ≤ (t : ℝ) - 1)
      (by linarith only [insideScale]) A₀ h₀
    simp only [shiftCorrection, abs_mul, abs_of_nonneg nonneg]
    calc
      _ ≤ (2 * A * h) * A := mul_le_mul upper cb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · obtain ⟨nonneg, upper⟩ := correction_bound N₂ (by linarith [Nat.cast_nonneg (α := ℝ) u] :
      0 ≤ (t : ℝ) + u - 1) (by linarith only [outsideScale]) A₀ h₀
    simp only [shiftCorrection, abs_mul, neg_div, abs_neg, abs_of_nonneg nonneg]
    calc
      _ ≤ (2 * A * h) * A := mul_le_mul upper cb (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- Exact sum of the central scores in the prescribed-hole experiment. -/
theorem total_hole_score (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) {G : Finset (Fin n)}
    (hG : G ⊆ inside n m) (hG₀ : G.Nonempty) {c : Fin n → ℝ}
    (centre : Centred m c) :
    (∑ i ∈ range r, dmean n m t u (pin .hole m G)
      (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) + mean G c =
        ((t : ℝ) - 1) / ((m : ℝ) - 1) * mean G c := by
  simp_rw [zero_rank_pinned_mean .hole s ht rep _ hG hG₀ centre]
  exact hole_shift r m K t s.hm (by have := s.hm; omega) (mean G c)

/-- Exact sum of the central scores in the prescribed-repeat experiment. -/
theorem total_repeat_score (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    {G : Finset (Fin n)} (hG : G ⊆ (inside n m)ᶜ) (hG₀ : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) :
    (∑ i ∈ range r, dmean n m t u (pin .repeatLabel m G)
      (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) - mean G c =
        -((t : ℝ) + u - 1) / (((n - m : ℕ) : ℝ) - 1) * mean G c := by
  simpa only [signedMean, shiftCorrection, sub_eq_add_neg] using
    total_pinned_score .repeatLabel s ht rep hrep two hG hG₀ centre

/-- The total signed shift error in a prescribed-hole experiment. -/
theorem hole_shift_bound (s : Frame r n t u d m K L) (ht : 2 ≤ t)
    (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    {G : Finset (Fin n)} (hG : G ⊆ inside n m) (hG₀ : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) {h A : ℝ}
    (h₀ : 0 ≤ h) (A₀ : 0 ≤ A) (bound : ∀ x, |c x| ≤ A)
    (insideScale : (t : ℝ) ≤ A * h * m)
    (outsideScale : (t : ℝ) + u ≤ A * h * ((n - m : ℕ) : ℝ)) :
    |(∑ i ∈ range r, dmean n m t u (pin .hole m G)
      (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) +
        mean G c| ≤ 2 * A ^ 2 * h := by
  simpa only [signedMean] using
    pinned_shift_bound .hole s ht rep hrep two hG hG₀ centre h₀ A₀ bound insideScale outsideScale

/-- The total signed shift error in a prescribed-repeat experiment. -/
theorem repeat_shift_bound (s : Frame r n t u d m K L) (ht : 2 ≤ t)
    (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    {G : Finset (Fin n)} (hG : G ⊆ (inside n m)ᶜ) (hG₀ : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) {h A : ℝ}
    (h₀ : 0 ≤ h) (A₀ : 0 ≤ A) (bound : ∀ x, |c x| ≤ A)
    (insideScale : (t : ℝ) ≤ A * h * m)
    (outsideScale : (t : ℝ) + u ≤ A * h * ((n - m : ℕ) : ℝ)) :
    |(∑ i ∈ range r, dmean n m t u (pin .repeatLabel m G)
      (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) -
        mean G c| ≤ 2 * A ^ 2 * h := by
  simpa only [signedMean, sub_eq_add_neg] using
    pinned_shift_bound .repeatLabel s ht rep hrep two hG hG₀ centre h₀ A₀ bound insideScale outsideScale

end Last.Signs
