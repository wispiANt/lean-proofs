module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Bernstein
public import Joined.Location.PrefixNormal

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- A rank is a centered two-valued score with a dilute variance
parameter at most its mean. -/
theorem prefix_rank_bernstein {L d m : ℕ} (hd : 0 < d) (hdL : d ≤ L)
    (hm : 0 < m) (hmL : m < L) (z : ℝ) (hz : 0 ≤ z) :
    let μ := (d:ℝ)*m/L
    sprob (univ : Row L) d (fun X => z ≤ |(prefixCount m X:ℝ)-μ|) ≤
      2 * Real.exp (-(1/4:ℝ)*min (z^2/μ) z) := by
  intro μ
  have hL : 0 < L := hm.trans hmL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have hML : (m:ℝ) < L := by exact_mod_cast hmL
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  let a := prefixCoeff L m
  have hA : ∑ x ∈ (univ : Row L), a x = 0 := prefix_coeff_centered hL hmL.le
  have hAbs : ∀ x ∈ (univ : Row L), |a x| ≤ (1:ℝ) := by
    intro x _
    have h₀ := div_nonneg hM.le hL'.le
    have h₁ := (div_le_one hL').2 hML.le
    unfold a prefixCoeff
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have hTail := WindowSlices.score_bernstein_tail (M := (univ : Row L))
    (k := d) (b := a) (by simpa using hdL) hA hAbs hz
  have hScore : sprob (univ : Row L) d (fun X => z ≤ |∑ i ∈ X, a i|) =
      sprob (univ : Row L) d (fun X => z ≤ |(prefixCount m X:ℝ)-μ|) := by
    unfold sprob
    apply smean_congr
    intro X _ hX
    have hh := score_prefix_coeff (m := m) (mem_slice.mpr hX)
    change (∑ x ∈ X, a x) = _ at hh
    have he : (∑ x ∈ X, a x) = (prefixCount m X:ℝ)-μ := by rw [hh]; dsimp [μ]; ring
    simp only [he]
  rw [← hScore]
  apply hTail.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  simp only [card_univ,Fintype.card_fin,div_one]
  have hsum := prefix_coeff_second_moment hL hmL.le
  change (∑ i : Fin L, a i^2) = _ at hsum
  rw [hsum]
  have hv : 0 < (d:ℝ)/L*((m:ℝ)*(1-(m:ℝ)/L)) := by
    exact mul_pos (div_pos hD hL') (mul_pos hM (sub_pos.mpr ((div_lt_one hL').mpr hML)))
  have hv' : (d:ℝ)/L*((m:ℝ)*(1-(m:ℝ)/L)) ≤ μ := by
    unfold μ
    calc
      _ ≤ (d:ℝ)/L*((m:ℝ)*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hM.le) (by positivity)
      _ = _ := by ring
  have hMin := min_le_min_right z (div_le_div_of_nonneg_left (sq_nonneg z) hv hv')
  linarith only [hMin]

end Window.Location
