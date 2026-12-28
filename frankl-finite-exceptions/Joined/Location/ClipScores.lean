module

public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset

/-- Clipping changes only coordinates outside the retained interval. The two
applications use different sizes for the exceptional set and the old maximum. -/
theorem clipped_score_displacement {ι : Type*} (S E : Finset ι)
    (v : ι → ℝ) (lo hi B : ℝ) (hlo : -B ≤ lo) (hhi : hi ≤ B)
    (horder : lo ≤ hi) (hv : ∀ i ∈ S, |v i| ≤ B)
    (hinterior : ∀ i ∈ S, i ∉ E → lo ≤ v i ∧ v i ≤ hi) :
    (∑ i ∈ S, (min hi (max lo (v i)) - v i)^2) ≤ E.card * (2 * B)^2 := by
  classical
  let f := fun i => (min hi (max lo (v i)) - v i)^2
  have hsum : ∑ i ∈ S ∩ E, f i = ∑ i ∈ S, f i := by
    apply sum_subset inter_subset_left
    intro i hi hout
    have h := hinterior i hi (fun hE => hout (mem_inter.mpr ⟨hi, hE⟩))
    simp [f, max_eq_right h.1, min_eq_right h.2]
  change ∑ i ∈ S, f i ≤ _
  rw [← hsum]
  calc
    _ ≤ ∑ i ∈ S ∩ E, (2 * B)^2 := by
      apply sum_le_sum
      intro i hiMem
      have hb := abs_le.mp (hv i (mem_inter.mp hiMem).1)
      have hclip : -B ≤ min hi (max lo (v i)) :=
        le_min (hlo.trans horder) (hlo.trans (le_max_left _ _))
      have hclip' : min hi (max lo (v i)) ≤ B := (min_le_left _ _).trans hhi
      have hdiff : |min hi (max lo (v i)) - v i| ≤ 2 * B := abs_le.mpr
        ⟨by linarith [hb.2], by linarith [hb.1]⟩
      dsimp [f]
      rw [← sq_abs (min hi (max lo (v i)) - v i)]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hdiff)).2 hdiff
    _ = ((S ∩ E).card : ℝ) * (2 * B)^2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast card_le_card (inter_subset_right : S ∩ E ⊆ E)

/-- Centering the clipped vector cannot increase its squared distance to an
already centered vector. This holds for every finite normalization factor. -/
theorem centered_clip_displacement {ι : Type*} (S : Finset ι) (v w : ι → ℝ)
    (c : ℝ) (hv : ∑ i ∈ S, v i = 0) (hc : (S.card : ℝ) * c = ∑ i ∈ S, w i) :
    (∑ i ∈ S, (w i - c - v i)^2) ≤ ∑ i ∈ S, (w i - v i)^2 := by
  have hident :
      (∑ i ∈ S, (w i - c - v i)^2) =
        (∑ i ∈ S, (w i - v i)^2) - (S.card : ℝ) * c^2 := by
    calc
      _ = ∑ i ∈ S, ((w i - v i)^2 - 2 * c * (w i - v i) + c^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hv,
          sub_zero, ← hc]
        ring
  rw [hident]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end Location
