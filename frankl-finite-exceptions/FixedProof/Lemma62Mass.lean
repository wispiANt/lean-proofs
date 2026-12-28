module

public import FixedProof.Lemma62Statements
public import FixedProof.LocationRemoval
public import FixedProof.CutoffCentralData
public import FixedProof.ModifiedSizeBound
public import FixedProof.LongUpperTail

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1900000 in
/-- Lemma 62(c) closed against the actual location theorem, with the
original far upper tail estimated on the uniform slice. -/
theorem range_three_lemma62c {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) : RangeThree62C r ξ := by
  intro δ δ0 δband
  obtain ⟨C, Tm, γm, C0, γm0, loss⟩ := removed_mass_of_location hr hξ0 hξ1 δ0
  obtain ⟨Ta, γa, a, γa0, a0, atom⟩ := original_cut_atom_lower hr hξ0
  obtain ⟨γf, γf0, clip⟩ := long_clip_at_cut hr
  obtain ⟨Ts, scale⟩ := range_three_scales hr hξ0 (ε := 1 / 4) (by norm_num)
  let H := 2 * momC 30 * (4 : ℝ) ^ 30
  have H0 : 0 < H := by dsimp [H]; have := momC_pos (30 : ℝ); positivity
  let γ := min (min γm γa) (min γf (1 / 2))
  refine ⟨(2 * C + H) / a, max (max Tm Ta) Ts, γ, by positivity,
    lt_min (lt_min γm0 γa0) (lt_min γf0 (by norm_num)), ?_⟩
  intro x K₀ m K η hx hlog hw hn hη cut L P c cross f
  let removed (X : Finset (Fin x.n)) : ℝ :=
    if X ∈ x.F ∧ ¬ f.acc (((X ∩ inside x.n m).card : ℤ) - K) X then 1 else 0
  have Tl := (le_max_left _ _).trans hx
  have ηl := hη.trans (min_le_left _ _)
  have ηr := hη.trans (min_le_right _ _)
  have ⟨_, frame, _, _⟩ := clip cut (ηr.trans (min_le_left _ _))
  obtain ⟨_, hW⟩ := atom x m K η ((le_max_right _ _).trans Tl) hlog (ηl.trans (min_le_right _ _)) cut
  obtain ⟨cross', gone⟩ := loss x K₀ m K L η ((le_max_left _ _).trans Tl)
    hlog hw hn (ηl.trans (min_le_left _ _)) cut
  have lost : Locate.E x.d removed ≤ C / x.w := gone
  have P0 : 0 < P := cut.P0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := cut.m0; omega)
  have P2 : 2 ≤ P := by
    have bound := cut.P_inv_le.trans (ηr.trans (min_le_right _ _))
    exact le_of_one_div_le_one_div P0 bound
  let R := (m : ℝ) ^ (3 / 5 : ℝ)
  have rP : P ≤ R := by
    change √(m : ℝ) ≤ _
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)
  have lR : R / 2 ≤ (L : ℝ) := by
    have h := Nat.lt_floor_add_one R
    change R < (L : ℝ) + 1 at h
    linarith only [rP, P2, h]
  have l0 : (0 : ℝ) < L := by linarith only [P2, rP, lR]
  have drift := (scale x.toData ((le_max_right _ _).trans hx) hlog cut).1
  have tP : (x.t : ℝ) ≤ P / 4 := by
    have h := (div_le_iff₀ P0).mp drift
    linarith only [h]
  have hcenter : (x.d : ℝ) * (m / x.n : ℝ) - K ≤ (L : ℝ) / 2 := by
    linarith only [(cut_offset_correction cut).2, tP, lR, rP]
  have upperMoment := upper_tail_of_count_moment cut (by exact_mod_cast l0) hcenter 30 (by norm_num)
  have upper' : upper m x.d K x.F L ≤ H / (m : ℝ) := by
    have r0 : 0 < R := by dsimp [R]; positivity
    have ratio : 2 * P / (L : ℝ) ≤ 4 * P / R := by
      rw [div_le_div_iff₀ l0 r0]
      nlinarith only [mul_le_mul_of_nonneg_right lR P0.le]
    have eq : (P / R) ^ 30 = 1 / (m : ℝ) ^ 3 := by
      dsimp [P, R]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub cut.m0', ← Real.rpow_mul_natCast cut.m0'.le]
      have expEq : ((1 / 2 : ℝ) - 3 / 5) * (30 : ℕ) = -3 := by norm_num
      rw [expEq, Real.rpow_neg cut.m0'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (one_div ((m : ℝ) ^ (3 : ℕ))).symm
    have pEq : (4 * P / R) ^ 30 = 4 ^ 30 / (m : ℝ) ^ 3 := by
      rw [mul_div_assoc, mul_pow, eq, mul_one_div]
    have h := pow_le_pow_left₀ (show 0 ≤ 2 * P / (L : ℝ) by positivity) ratio 30
    have coeff := momC_pos (30 : ℝ)
    have result := upperMoment.trans (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) coeff.le))
    rw [pEq] at result
    refine result.trans ?_
    dsimp [H]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity) cut.m0'
    nlinarith only [mul_nonneg (sub_nonneg.mpr m1) (show 0 ≤ (m : ℝ) ^ 2 + m by positivity)]
  have hB : (r - 1) * L ≤ K := by
    have fit : (r + 2) * ((r - 1) * L + r) ≤ K := frame.hK
    have h := Nat.mul_le_mul_right ((r - 1) * L + r) (show 1 ≤ r + 2 by omega)
    omega
  have hL : K + L ≤ x.d := by
    have fit : (r + 2) * ((r - 1) * L + r) + (x.u + x.t - 1) + K ≤ x.d := frame.he
    have h := Nat.mul_le_mul_right ((r - 1) * L + r) (show 1 ≤ r + 2 by omega)
    have Lb : L ≤ (r - 1) * L := by
      simpa using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
    omega
  have mass := score_clip_mass_bound cut frame hB hL cross
    (D := δ * P)
  refine le_trans ?_ mass
  have lost' : Locate.E x.d removed ≤ 2 * C / (m : ℝ) := by
    have w0 := x.w_pos
    refine lost.trans ?_
    rw [div_le_div_iff₀ w0 cut.m0']
    nlinarith only [mul_le_mul_of_nonneg_left (range_two_width cut).2 C0.le]
  have norm : (2 * C + H) / (m : ℝ) ≤ (2 * C + H) / a * (weight x.n x.d m K / P) := by
    have h := div_le_div_of_nonneg_right hW P0.le
    have eq : a / P / P = a / (m : ℝ) := by
      rw [div_div, ← sq, Real.sq_sqrt cut.m0'.le]
    rw [eq] at h
    have step := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 * C + H) / a by positivity)
    refine le_trans ?_ step
    apply le_of_eq
    field_simp
  change -((2 * C + H) / a * (weight x.n x.d m K / P)) ≤
    -Last.upper m x.d K x.F L - Locate.E x.d removed
  rw [add_div] at norm
  linarith only [lost', upper', norm]

end Last
