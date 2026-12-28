module

public import Joined.Location.ClipNormalize

@[expose] public section

namespace Location

open Finset

/-- Explicit centred normalized clip. An end estimate for the two
clipping levels gives a maximum-coefficient bound, and the size of the
exceptional set controls the squared change. -/
theorem clipped_score_construction {α : Type*} [DecidableEq α] [LinearOrder α]
    (M E : Finset α) (v : α → ℝ) (p lo hi A B : ℝ)
    (hp : 0 < p) (hM : M.Nonempty) (hv₀ : ∑ x ∈ M, v x = 0)
    (hv₂ : p*∑ x ∈ M, v x^2 = 1) (hv : Monotone v)
    (hAB : A ≤ B) (hlo : -A ≤ lo) (hhi : hi ≤ A) (hord : lo ≤ hi)
    (hB : ∀ x ∈ M, |v x| ≤ B)
    (hI : ∀ x ∈ M, x ∉ E → lo ≤ v x ∧ v x ≤ hi)
    (hSmall : p*E.card*(2*B)^2 ≤ 1/4) :
    ∃ w : α → ℝ, Monotone w ∧ (∑ x ∈ M, w x) = 0 ∧ p*∑ x ∈ M, w x^2 = 1 ∧
      (∀ x ∈ M, |w x| ≤ 4*A) ∧
      p*∑ x ∈ M, (w x-v x)^2 ≤ 4*(p*E.card*(2*B)^2) ∧
      (∀ x y, v x = v y → w x = w y) := by
  let w₀ (x : α) := min hi (max lo (v x))
  let c := (∑ x ∈ M, w₀ x)/(M.card:ℝ)
  let w₁ (x : α) := w₀ x-c
  let σ := √(p*∑ x ∈ M, (w₁ x)^2)
  let D := p*E.card*(2*B)^2
  have hA : 0 ≤ A := by linarith only [hlo,hhi,hord]
  have hN : (0:ℝ) < M.card := by exact_mod_cast hM.card_pos
  have hc : (M.card:ℝ)*c = ∑ x ∈ M, w₀ x := by dsimp [c]; field_simp
  have h₀ (x : α) : -A ≤ w₀ x ∧ w₀ x ≤ A :=
    ⟨le_min (hlo.trans hord) (hlo.trans (le_max_left _ _)),(min_le_left _ _).trans hhi⟩
  have hcl : -A ≤ c := by
    apply (le_div_iff₀ hN).mpr
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => (h₀ x).1
  have hch : c ≤ A := by
    apply (div_le_iff₀ hN).mpr
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => (h₀ x).2
  have hclip := clipped_score_displacement M E v lo hi B (by linarith) (hhi.trans hAB)
    hord hB hI
  have hdist : p*(∑ x ∈ M, (w₁ x-v x)^2) ≤ D := by
    have h := (centered_clip_displacement M v w₀ c hv₀ hc).trans hclip
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by dsimp [D]; ring)
  have hnorm := normalized_clip_close M v w₁ p D hp (by linarith only [hSmall]) hv₂ hdist
  change 0 < σ ∧ p * ∑ x ∈ M, (w₁ x/σ)^2 = 1 ∧ _ at hnorm
  have hσ : 1/2 ≤ σ := by
    have hgap := weighted_norm_gap M w₁ v p hp.le
    rw [hv₂,Real.sqrt_one] at hgap
    change (σ-1)^2 ≤ _ at hgap
    by_contra! h
    nlinarith only [hgap,hdist,hSmall, hnorm.1, mul_pos (show 0 < 1/2-σ by linarith)
      (show 0 < 3/2-σ by linarith)]
  refine ⟨fun x => w₁ x/σ, ?_, ?_, hnorm.2.1, ?_, hnorm.2.2, ?_⟩
  · intro x y hxy
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (min_le_min_left _ (max_le_max_left _ (hv hxy))) _) hnorm.1.le
  · rw [← sum_div]
    unfold w₁
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,sub_self,zero_div]
  · intro x _
    rw [abs_div, abs_of_pos hnorm.1,div_le_iff₀ hnorm.1]
    have hW : |w₁ x| ≤ 2*A := by
      have h := h₀ x
      exact abs_le.mpr ⟨by dsimp [w₁]; linarith,by dsimp [w₁]; linarith⟩
    nlinarith only [hW,mul_nonneg hA (sub_nonneg.mpr hσ)]
  · intro x y h
    simp only [w₁,w₀,h]

end Location
