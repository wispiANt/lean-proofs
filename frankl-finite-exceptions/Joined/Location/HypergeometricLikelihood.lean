module

public import Joined.Location.RankLikelihood
public import Joined.Location.RankNormalization
public import Joined.Window.Ranks

@[expose] public section

namespace Window.Location

open Finset
open scoped BigOperators

private theorem rank_weight_pos {a : Parameters} {b : Split a} {j : ℤ}
    (hj : (b.rank j).Nonempty) : 0 < b.W j := by
  unfold Split.W
  have ht : b.rank j ⊆ slice a.n a.d := filter_subset _ _
  exact div_pos (by exact_mod_cast card_pos.mpr hj)
    (by exact_mod_cast card_pos.mpr (hj.mono ht))

/-- Two finite populations with the same row size and reference rank have
only two factors in their successive likelihood ratio. -/
theorem hypergeometric_likelihood_step {a a' : Parameters} (b : Split a) (b' : Split a')
    (hd : a.d = a'.d) (hK : b.K = b'.K)
    (hm : b.m ≤ a.n) (hm' : b'.m ≤ a'.n) (hk : b.K ≤ a.d)
    (j : ℤ) (hR : (b.rank j).Nonempty) (hR' : (b'.rank j).Nonempty)
    (hNext : (b.rank (j + 1)).Nonempty) (hNext' : (b'.rank (j + 1)).Nonempty) :
    (b.W (j + 1) / b'.W (j + 1)) / (b.W j / b'.W j) =
      (1 + ((b.m : ℝ) - b'.m) / ((b'.m : ℝ) - b'.K - j)) *
      (1 + ((b'.N : ℝ) - b.N) / ((b.N : ℝ) - b.g + j + 1)) := by
  have hG : b.g = b'.g := by simp [Split.g, hd, hK]
  have hk' : b'.K ≤ a'.d := by simpa [hd, hK] using hk
  have hRatio := rank_ratio b j hm hk hR
  have hRatio' := rank_ratio b' j hm' hk' hR'
  obtain ⟨hKpos, _, _, hGpos⟩ := rank_bounds hm hk hR
  obtain ⟨_, hKupper, _, hGupper⟩ := rank_bounds hm' hk' hNext'
  obtain ⟨_, _, hGnext, _⟩ := rank_bounds hm hk hNext
  have h₁ : 0 < (b'.m : ℝ) - b'.K - j := by exact_mod_cast (show (0 : ℤ) < b'.m - b'.K - j by omega)
  have h₂ : 0 < (b.g : ℝ) - j := by exact_mod_cast (show (0 : ℤ) < b.g - j by omega)
  have h₃ : 0 < (b.K : ℝ) + j + 1 := by exact_mod_cast (show (0 : ℤ) < b.K + j + 1 by omega)
  have h₄ : 0 < (b.N : ℝ) - b.g + j + 1 := by exact_mod_cast (show (0 : ℤ) < b.N - b.g + j + 1 by omega)
  have h₅ : 0 < (b'.N : ℝ) - b'.g + j + 1 := by
    obtain ⟨_, _, _, h⟩ := rank_bounds hm' hk' hR'
    exact_mod_cast (show (0 : ℤ) < b'.N - b'.g + j + 1 by omega)
  rw [div_div_div_comm, hRatio, hRatio']
  unfold rankRatio
  rw [← hK] at h₁ ⊢
  rw [← hG] at h₅ ⊢
  rw [rank_ratio_quotient _ _ _ _ _ _ _ h₁.ne' h₂.ne' h₃.ne' h₄.ne' h₅.ne']
  congr 1
  · field_simp
    <;> ring
  · field_simp
    <;> ring

/-- Finite central-window likelihood estimate. The retained mass and signed
moments determine the central normalization. -/
theorem hypergeometric_central_likelihood {a a' : Parameters} (b : Split a) (b' : Split a')
    (hd : a.d = a'.d) (hK : b.K = b'.K)
    (hm : b.m ≤ a.n) (hm' : b'.m ≤ a'.n) (hk : b.K ≤ a.d)
    {J : ℕ} (hJ : 0 < J) {m₁ m₂ e : ℝ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (he : 0 ≤ e)
    (hInside : b'.m ≤ b.m) (hOutside : b.N ≤ b'.N)
    (hJ₁ : (J : ℝ) ≤ m₁) (hJ₂ : (J : ℝ) ≤ m₂)
    (hRanks : ∀ j : ℤ, |j| ≤ J → (b.rank j).Nonempty ∧ (b'.rank j).Nonempty)
    (hBases : ∀ j : ℤ, |j| ≤ J →
      m₁ ≤ (b'.m : ℝ) - b'.K - j ∧ m₂ ≤ (b.N : ℝ) - b.g + j + 1)
    (hMass : |(∑ j ∈ Icc (-(J : ℤ)) J, b.W j) - 1| ≤ e)
    (hMass' : |(∑ j ∈ Icc (-(J : ℤ)) J, b'.W j) - 1| ≤ e) :
    let S := Icc (-(J : ℤ)) J
    let R (j : ℤ) := b.W j / b'.W j
    let A := Real.log (R 1 / R 0)
    let inside := (b.m : ℝ) - b'.m
    let outside := (b'.N : ℝ) - b.N
    let B := inside / m₁ + outside / m₂
    let T := (B + B)^2 + (inside / m₁^2 + outside / m₂^2)
    let η := |A| * |∑ j ∈ S, b'.W j * (j : ℝ)| +
      T * ∑ j ∈ S, b'.W j * (j : ℝ)^2
    (B + B) * J ≤ 1 → e + η ≤ 1 / 4 →
      |R 0 - 1| ≤ 3 * e + 2 * η ∧
      ∀ j ∈ S, |R j - 1| ≤ 3 * e + 2 * η +
        2 * (|A| * |(j : ℝ)| + T * (j : ℝ)^2) := by
  dsimp only
  let S := Icc (-(J : ℤ)) J
  let R (j : ℤ) := b.W j / b'.W j
  let A := Real.log (R 1 / R 0)
  let inside := (b.m : ℝ) - b'.m
  let outside := (b'.N : ℝ) - b.N
  let B := inside / m₁ + outside / m₂
  let T := (B + B)^2 + (inside / m₁^2 + outside / m₂^2)
  have hI : 0 ≤ inside := sub_nonneg.mpr (by exact_mod_cast hInside)
  have hO : 0 ≤ outside := sub_nonneg.mpr (by exact_mod_cast hOutside)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  intro hSmall hNorm
  have hR (j : ℤ) (hj : |j| ≤ J) : 0 < R j := by
    exact div_pos (rank_weight_pos (hRanks j hj).1) (rank_weight_pos (hRanks j hj).2)
  have hStep (j : ℤ) (hj : -(J : ℤ) ≤ j) (hj' : j < J) :
      R (j + 1) / R j =
        (1 + inside / ((b'.m : ℝ) - b'.K - j)) *
          (1 + outside / ((b.N : ℝ) - b.g + 1 + j)) := by
    have hHere := hRanks j (abs_le.mpr ⟨hj, hj'.le⟩)
    have hNext := hRanks (j + 1) (abs_le.mpr (by omega))
    simpa only [R, inside, outside, add_right_comm _ (1 : ℝ)] using
      hypergeometric_likelihood_step b b' hd hK hm hm' hk j hHere.1 hHere.2 hNext.1 hNext.2
  have hBases' (j : ℤ) (hj : |j| ≤ J) :
      m₁ ≤ (b'.m : ℝ) - b'.K - j ∧ m₂ ≤ (b.N : ℝ) - b.g + 1 + j := by
    simpa only [add_right_comm _ (1 : ℝ)] using hBases j hj
  have hExpand (j : ℤ) (hj : j ∈ S) :
      |R j / R 0 - 1 - (j : ℝ) * A| ≤ T * (j : ℝ)^2 := by
    have hj' := abs_le.mpr (mem_Icc.mp hj)
    have hjReal : |(j : ℝ)| ≤ J := by exact_mod_cast hj'
    exact (rank_likelihood_affine_of_factors hI hO h₁ h₂ hJ hR hBases' hStep j hj'
      (hjReal.trans hJ₁) (hjReal.trans hJ₂)
      ((mul_le_mul_of_nonneg_left hjReal (add_nonneg hB hB)).trans hSmall)).2
  exact normalize_rank_likelihood S b.W b'.W (R 0) A T e (hR 0 (by simp)) hT he
    (fun j hj => rank_weight_pos (hRanks j (abs_le.mpr (mem_Icc.mp hj))).2)
    hMass hMass' hExpand hNorm

end Window.Location
