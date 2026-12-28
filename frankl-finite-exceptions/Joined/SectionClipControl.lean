module

public import Joined.G4ClipControl

@[expose] public section

/-! Centering and clipping for a bounded Gaussian normal of arbitrary norm. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem section_clip_center_approximation {M L : ℕ} (hL : 0 < L) (hM : 2*L ≤ M)
    (v : Vec M) (hv : Antitone v) (hv₀ : ∑ j, v j = 0) (hv₁ : ‖v‖ ≤ 2) :
    let c := clipCoefficients v ⟨L-1,by omega⟩ ⟨M-L,by omega⟩
    let w := centerVector c
    ‖w-v‖^2 ≤ 4*‖(endPrefixSpan M L).starProjection v‖^2 + 32*((L:ℝ)/M) ∧
    Antitone w.ofLp ∧ (∑ j,w j) = 0 ∧ ∀ j, |w j| ≤ 4/Real.sqrt (L:ℝ) := by
  intro c w
  have hp : 0 < M := by omega
  let l : Fin M := ⟨L-1,by omega⟩
  let u : Fin M := ⟨M-L,by omega⟩
  have hlu : l ≤ u := by change L-1 ≤ M-L; omega
  refine ⟨?_,centerVector_antitone _ (clipCoefficients_antitone v hv l u),
    centerVector_sum_zero hp c,?_⟩
  · have hl := endPrefix_coordinate_energy hp v hv₀ (Iio l) (L := L) (fun i hi =>
      Or.inl (by have h := mem_Iio.mp hi; change i.val < L-1 at h; omega))
    have hu := endPrefix_coordinate_energy hp v hv₀ (Ioi u) (L := L) (fun i hi =>
      Or.inr (by have h := mem_Ioi.mp hi; change M-L < i.val at h; omega))
    have he := (centerVector_distance hp v c hv₀).trans (clip_difference_energy v hv l u hlu)
    have hv₂ : ‖v‖^2 ≤ 4 := by
      nlinarith only [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hv₁),hv₁]
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have hM' : (0:ℝ) < M := by exact_mod_cast hp
    have hLM : 2*(L:ℝ) ≤ M := by exact_mod_cast hM
    have hl' : (l.val:ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have hu' : (u.val:ℝ) = (M:ℝ)-L := Nat.cast_sub (by omega)
    have hleft : (l.val:ℝ)/((M:ℝ)-l.val) ≤ 2*((L:ℝ)/M) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) hM']
      nlinarith only [mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ (M:ℝ)+2*L),
        mul_nonneg hL'.le (sub_nonneg.mpr hLM)]
    have hright : ((M:ℝ)-u.val)/((u.val:ℝ)+1) ≤ 2*((L:ℝ)/M) := by
      rw [hu',← mul_div_assoc,div_le_div_iff₀ (by linarith) hM']
      nlinarith only [mul_nonneg hL'.le (sub_nonneg.mpr hLM),hL']
    have hMul₁ := mul_le_mul hleft hv₂ (sq_nonneg _) (by positivity : 0 ≤ 2*((L:ℝ)/M))
    have hMul₂ := mul_le_mul hright hv₂ (sq_nonneg _) (by positivity : 0 ≤ 2*((L:ℝ)/M))
    linarith only [he,hl,hu,hMul₁,hMul₂]
  · intro j
    have hlo : (L:ℝ) ≤ (l.val:ℝ)+1 := by exact_mod_cast (by change L ≤ L-1+1; omega)
    have hhi : (L:ℝ) ≤ (M:ℝ)-(u.val:ℝ) := by
      rw [show (u.val:ℝ) = (M:ℝ)-L from Nat.cast_sub (by omega)]
      ring_nf
      exact le_rfl
    have hb (i : Fin M) : |c i| ≤ 2/Real.sqrt (L:ℝ) :=
      (clipCoefficients_abs_le v hv l u hlu (L:ℝ) (by positivity) hlo hhi i).trans
        (div_le_div_of_nonneg_right hv₁ (Real.sqrt_nonneg _))
    simpa only [← mul_div_assoc,show (2:ℝ)*2 = 4 by norm_num] using
      centerVector_coordinate_bound hp c _ hb j

end Diffuse
