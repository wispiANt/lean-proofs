module

public import Joined.SectionSequenceBounds
public import Joined.SectionTransferScores

@[expose] public section

/-! Vanishing score errors at the original slice rate. -/

open Filter Finset Window Set
open scoped Topology
noncomputable section

namespace Diffuse

theorem section_log_over_sqrt_limit (S : ℕ → ℕ) (hS : Tendsto S atTop atTop) :
    Tendsto (fun i => (2*Real.log (2+(S i:ℝ))+5)/Real.sqrt (2+(S i:ℝ))) atTop (𝓝 0) := by
  have hS' : Tendsto (fun i => 2+(S i:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num))
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS)
  have hlog : Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hinv : Tendsto (fun i => (Real.sqrt (2+(S i:ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hS')
  have h := ((hlog.comp hS').const_mul 2).add (hinv.const_mul 5)
  refine (by simpa only [mul_zero,add_zero] using h : Tendsto _ atTop (𝓝 (0:ℝ))).congr
    (fun i => by dsimp only [Function.comp_apply]; ring)

theorem section_score_error_limits (s : Sequence) (hs : s.Base) (B S : ℕ → ℕ)
    (hS : Tendsto S atTop atTop) (P : ℕ → ℝ) (hP : ∀ᶠ i in atTop, 1 ≤ P i)
    (ζ : ∀ i, Fin (2*B i*(s.params i).r) → ℝ) (hζ : ∀ i j, |ζ i j| ≤ 1)
    (hB : Tendsto (fun i => (B i:ℝ)*(s.params i).θ) atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C) :
    let r (i : ℕ) : ℝ := (s.params i).r
    let σ (i : ℕ) := g4Sigma (s.params i)
    let L (i : ℕ) := (s.params i).r*S i
    let A (i : ℕ) := Real.log (2+(S i:ℝ))+1
    Tendsto (fun i => 4*C*(A i+Real.log (2+(L i:ℝ)/r i)+4)/(σ i*Real.sqrt (L i:ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun i => |(∑ j, ζ i j)/P i| * |1/r i-(s.params i).p|) atTop (𝓝 0) := by
  intro r σ L A
  constructor
  · have hlim := (section_log_over_sqrt_limit S hS).const_mul (8*C)
    rw [mul_zero] at hlim
    refine tendsto_const_nhds.squeeze' hlim ?_ ?_
    · filter_upwards [G4_sigma_bounds s hs,G4_sampling_rates s hs] with i hi hri
      have hr : 0 < r i := by unfold r; exact_mod_cast (show 0 < (s.params i).r by have := hri.1; omega)
      have hA : 0 ≤ A i := by unfold A; linarith only [Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (S i); linarith : 1 ≤ 2+(S i:ℝ))]
      have hlog : 0 ≤ Real.log (2+(L i:ℝ)/r i) := Real.log_nonneg (by
        linarith only [div_nonneg (Nat.cast_nonneg (L i)) hr.le])
      exact div_nonneg (by positivity) (mul_nonneg hi.1.le (Real.sqrt_nonneg _))
    · filter_upwards [G4_sigma_bounds s hs,G4_sampling_rates s hs,hS.eventually_ge_atTop 2] with i hi hri hSi
      have hr : 0 < r i := by unfold r; exact_mod_cast (show 0 < (s.params i).r by have := hri.1; omega)
      have hQ : (L i:ℝ)/r i = S i := by
        unfold L r
        rw [Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ hr.ne']
      have hS' : (2:ℝ) ≤ S i := by exact_mod_cast hSi
      have hDen : Real.sqrt (2+(S i:ℝ)) ≤ 2*(σ i*Real.sqrt (L i:ℝ)) := by
        apply le_of_sq_le_sq _ (by exact mul_nonneg (by norm_num) (mul_nonneg hi.1.le (Real.sqrt_nonneg _)))
        rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
        have hh := mul_le_mul_of_nonneg_right hi.2.1 (Nat.cast_nonneg (L i) : (0:ℝ) ≤ L i)
        have he : (1/(2*r i))*L i = (S i:ℝ)/2 := by
          unfold r L
          push_cast
          field_simp [show (↑(s.params i).r:ℝ) ≠ 0 from hr.ne']
        rw [he] at hh
        nlinarith only [hh,hS']
      rw [hQ,show A i+Real.log (2+(S i:ℝ))+4 = 2*Real.log (2+(S i:ℝ))+5 by unfold A; ring]
      have hN : 0 ≤ 4*C*(2*Real.log (2+(S i:ℝ))+5) :=
        mul_nonneg (by positivity) (by linarith only [Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (S i); linarith : 1 ≤ 2+(S i:ℝ))])
      have hl : 0 < Real.sqrt (2+(S i:ℝ))/2 := by positivity
      refine (div_le_div_of_nonneg_left hN hl (by linarith only [hDen])).trans_eq ?_
      ring
  · have hlim := hB.const_mul 2
    rw [mul_zero] at hlim
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [hP,G4_sampling_rates s hs] with i hPi hRate
    let a := s.params i
    have hr : 0 < r i := by unfold r; exact_mod_cast (show 0 < (s.params i).r by have := hRate.1; omega)
    have hp : 0 < P i := by linarith
    have hRate' := rate_bound (hs.1 i).1 (hs.1 i).2.2.1
    have hpDiff : |1/r i-a.p| ≤ a.θ/r i := by
      rw [abs_of_nonpos (sub_nonpos.mpr hRate.2.2.2.1),neg_sub,le_div_iff₀ hr]
      change (a.p-1/r i)*r i ≤ a.θ
      have he : (a.p-1/r i)*r i = a.p*r i-1 := by field_simp
      rw [he,mul_comm,show r i*a.p = _ from hRate'.2.2.2]
      linarith only [hRate'.2.1]
    have hEnd : |(∑ j, ζ i j)/P i| ≤ 2*(B i:ℝ)*r i := by
      rw [abs_div,abs_of_pos hp]
      have h : abs (∑ j, ζ i j) ≤ 2*(B i:ℝ)*r i := calc
        _ ≤ ∑ j, abs (ζ i j) := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (2*B i*(s.params i).r), (1:ℝ) := sum_le_sum fun j _ => hζ i j
        _ = _ := by simp [nsmul_eq_mul,r]
      exact ((div_le_iff₀ hp).mpr
        (h.trans (le_mul_of_one_le_right (by positivity) hPi)))
    have h := mul_le_mul hEnd hpDiff (abs_nonneg _) (by positivity : 0 ≤ 2*(B i:ℝ)*r i)
    refine h.trans_eq ?_
    field_simp
    ring

end Diffuse
