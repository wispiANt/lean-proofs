module

public import Mathlib

@[expose] public section

/-!
# Finite rounding against positive deficits

The variables need not have the same outcome type. The proof chooses one outcome
at a time by conditional expectation. The potential takes a square root after
adding the remaining variance, so it also works when the variance is zero.
-/

namespace Brualdi.Round

noncomputable section

open Finset

variable {A : Type*} [Fintype A]

def energy (z : A → ℝ) : ℝ := ∑ a, z a ^ 2

lemma energy_nonneg (z : A → ℝ) : 0 ≤ energy z :=
  sum_nonneg fun _ _ => sq_nonneg _

section Single

variable {W : Type*} [Fintype W]

/-- A good outcome can be chosen from the positive support. -/
private lemma good_outcome (w : W → ℝ) (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (f g : W → ℝ) (h : ∑ o, w o * f o ≤ ∑ o, w o * g o) :
    ∃ o, 0 < w o ∧ f o ≤ g o := by
  by_contra! hbad
  obtain ⟨o, ho, hne⟩ := exists_ne_zero_of_sum_ne_zero (hn.trans_ne one_ne_zero)
  have hp := lt_of_le_of_ne (hw o) (Ne.symm hne)
  apply (not_lt_of_ge h)
  refine sum_lt_sum ?_ ?strict
  case strict => exact ⟨o, ho, mul_lt_mul_of_pos_left (hbad o hp) hp⟩
  intro a _
  rcases (hw a).eq_or_lt with ha | ha
  · simp [← ha]
  · exact (mul_lt_mul_of_pos_left (hbad a ha) ha).le

private lemma sqrt_average (w : W → ℝ) (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (q : W → ℝ) (hq : ∀ o, 0 ≤ q o) :
    (∑ o, w o * Real.sqrt (q o)) ≤ Real.sqrt (∑ o, w o * q o) := by
  have h := Real.sum_sqrt_mul_sqrt_le univ hw (fun o => mul_nonneg (hw o) (hq o))
  simp only [hn, Real.sqrt_one, one_mul, Real.sqrt_mul (hw _), ← mul_assoc,
    Real.mul_self_sqrt (hw _)] at h
  exact h

private lemma energy_step (w : W → ℝ) (hn : ∑ o, w o = 1)
    (y : W → A → ℝ) (hy : ∀ a, ∑ o, w o * y o a = 0) (z : A → ℝ) :
    (∑ o, w o * energy (z + y o)) = energy z + ∑ o, w o * energy (y o) := by
  simp only [energy, Pi.add_apply, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset W)) (t := (univ : Finset A)),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ o, (w o * (z a)^2 + 2 * z a * (w o * y o a) + w o * (y o a)^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hn, ← mul_sum, hy]
      ring

private lemma choose_step (w : W → ℝ) (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (y : W → A → ℝ) (hy : ∀ a, ∑ o, w o * y o a = 0)
    (r : W → ℝ) (hr : ∑ o, w o * r o = 0)
    (z : A → ℝ) (n R : ℝ) (hnn : 0 ≤ n) (hR : 0 ≤ R) :
    ∃ o, 0 < w o ∧ Real.sqrt (n * (energy (z + y o) + R)) ≤
      r o + Real.sqrt (n * (energy z + ((∑ a, w a * energy (y a)) + R))) := by
  apply good_outcome w hw hn _ _
  refine (sqrt_average w hw hn (fun o => n * (energy (z + y o) + R))
    (fun o => mul_nonneg hnn (add_nonneg (energy_nonneg _) hR))).trans ?_
  simp only [mul_add, sum_add_distrib, hr, zero_add, ← sum_mul, hn, one_mul]
  simp_rw [mul_left_comm (w _) n, ← mul_sum, energy_step w hn y hy]
  exact le_of_eq (congrArg Real.sqrt (by ring))

/-- Raw second moments also suffice for the variance hypothesis. -/
lemma variance_le_second_moment (w : W → ℝ) (hn : ∑ o, w o = 1)
    (v : W → A → ℝ) (μ : A → ℝ) (hμ : ∀ a, ∑ o, w o * v o a = μ a) :
    (∑ o, w o * ∑ a, (v o a - μ a)^2) ≤ ∑ o, w o * ∑ a, (v o a)^2 := by
  let y (o : W) (a : A) := v o a - μ a
  have hy (a : A) : ∑ o, w o * y o a = 0 := by
    simp only [y, mul_sub, sum_sub_distrib, hμ, ← sum_mul, hn, one_mul, sub_self]
  have h := energy_step w hn y hy μ
  have he (o : W) : μ + y o = v o := by ext a; simp [y]
  simp_rw [he] at h
  exact (le_add_of_nonneg_left (energy_nonneg μ)).trans_eq h.symm

end Single

variable {I : Type*} {Ω : I → Type*} [∀ i, Fintype (Ω i)]

private lemma choose_all (w : ∀ i, Ω i → ℝ)
    (hw : ∀ i o, 0 ≤ w i o) (hn : ∀ i, ∑ o, w i o = 1)
    (y : ∀ i, Ω i → A → ℝ) (hy : ∀ i a, ∑ o, w i o * y i o a = 0)
    (r : ∀ i, Ω i → ℝ) (hr : ∀ i, ∑ o, w i o * r i o = 0)
    (n : ℝ) (hnn : 0 ≤ n) (S : Finset I) (z : A → ℝ) :
    ∃ f : ∀ i, Ω i, (∀ i ∈ S, 0 < w i (f i)) ∧
      Real.sqrt (n * energy (z + ∑ i ∈ S, y i (f i))) ≤
        (∑ i ∈ S, r i (f i)) +
        Real.sqrt (n * (energy z + ∑ i ∈ S, ∑ o, w i o * energy (y i o))) := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have he (i : I) : Nonempty (Ω i) := by
      obtain ⟨o, _, _⟩ := exists_ne_zero_of_sum_ne_zero ((hn i).trans_ne one_ne_zero)
      exact ⟨o⟩
    exact ⟨fun i => Classical.choice (he i), by simp⟩
  | @insert i S hi ih =>
    have hR : 0 ≤ ∑ j ∈ S, ∑ o, w j o * energy (y j o) :=
      sum_nonneg fun j _ => sum_nonneg fun o _ => mul_nonneg (hw j o) (energy_nonneg _)
    obtain ⟨o, ho, hs⟩ := choose_step (w i) (hw i) (hn i) (y i) (hy i) (r i) (hr i)
      z n _ hnn hR
    obtain ⟨f, hf, h⟩ := ih (z + y i o)
    let g := Function.update f i o
    have hgf (j) (hj : j ∈ S) : g j = f j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hgi : g i = o := Function.update_self _ _ _
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [hgi]
      · rw [hgf j hj]
        exact hf j hj
    · rw [sum_insert hi, sum_insert hi, sum_insert hi, hgi,
        sum_congr rfl (fun j hj => congrArg (y j) (hgf j hj)),
        sum_congr rfl (fun j hj => congrArg (r j) (hgf j hj)), ← add_assoc z]
      linarith only [h, hs]

private lemma deficit_bound (z : A → ℝ) :
    2 * (∑ a, max (z a) 0) ≤ (∑ a, z a) + Real.sqrt (Fintype.card A * energy z) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : A => (1 : ℝ)) (fun a => |z a|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, sq_abs] at h
  rw [← Real.sqrt_mul (by positivity)] at h
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rcases le_total 0 (z a) with ha | ha
  · rw [max_eq_left ha, abs_of_nonneg ha]; linarith
  · rw [max_eq_right ha, abs_of_nonpos ha]; linarith

variable [Fintype I]

/-- Choose one supported outcome per variable, preserving payoff up to
the positive deficits and a bound in terms of the total variance.
A positive vector entry represents demand, a negative entry supply. -/
theorem independent_rounding
    (w : ∀ i, Ω i → ℝ) (p : ∀ i, Ω i → ℝ) (v : ∀ i, Ω i → A → ℝ)
    (μ : I → A → ℝ) (E : ℝ)
    (hw : ∀ i o, 0 ≤ w i o) (hn : ∀ i, ∑ o, w i o = 1)
    (hμ : ∀ i a, ∑ o, w i o * v i o a = μ i a)
    (hz : ∀ a, ∑ i, μ i a = 0)
    (hE : (∑ i, ∑ o, w i o * ∑ a, (v i o a - μ i a)^2) ≤ E) :
    ∃ f : ∀ i, Ω i, (∀ i, 0 < w i (f i)) ∧
      (∑ i, ∑ o, w i o * p i o) - Real.sqrt (Fintype.card A * E) / 2 ≤
      (∑ i, p i (f i)) - ∑ a, max (∑ i, v i (f i) a) 0 := by
  let y (i : I) (o : Ω i) (a : A) := v i o a - μ i a
  let P (i : I) := ∑ o, w i o * p i o
  let r (i : I) (o : Ω i) := 2 * (p i o - P i) - ∑ a, y i o a
  have hy (i : I) (a : A) : ∑ o, w i o * y i o a = 0 := by
    simp only [y, mul_sub, sum_sub_distrib, hμ, ← sum_mul, hn, one_mul, sub_self]
  have hr (i : I) : ∑ o, w i o * r i o = 0 := by
    simp only [r, mul_sub, sum_sub_distrib]
    rw [show (∑ o, w i o * ∑ a, y i o a) = 0 by
      simp only [mul_sum]; rw [sum_comm]; simp [hy]]
    simp only [mul_left_comm (w i _) 2, ← mul_sum, ← sum_mul, hn, one_mul, P]
    ring
  obtain ⟨f, hf, h⟩ := choose_all w hw hn y hy r hr (Fintype.card A) (by positivity)
    univ 0
  refine ⟨f, fun i => hf i (mem_univ _), ?_⟩
  let z (a : A) := ∑ i, v i (f i) a
  have hsum : (∑ i, y i (f i)) = z := by
    ext a
    simp [y, z, sum_sub_distrib, hz]
  have hr' : (∑ i, r i (f i)) =
      2 * ((∑ i, p i (f i)) - ∑ i, P i) - ∑ a, z a := by
    simp only [r, sum_sub_distrib, ← mul_sum]
    rw [sum_comm]
    simp [y, z, sum_sub_distrib, hz]
  have he0 : energy (0 : A → ℝ) = 0 := by simp [energy]
  rw [zero_add, he0, zero_add, hr', hsum] at h
  have hb := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE
    (Nat.cast_nonneg (α := ℝ) (Fintype.card A)))
  change (∑ i, P i) - _ ≤ (∑ i, p i (f i)) - ∑ a, max (z a) 0
  change Real.sqrt ((Fintype.card A : ℝ) * (∑ i, ∑ o, w i o * energy (y i o))) ≤ _ at hb
  linarith only [h, deficit_bound z, hb]

end
end Brualdi.Round
