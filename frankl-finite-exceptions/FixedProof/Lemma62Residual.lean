module

public import FixedProof.Lemma62Statements
public import FixedProof.LongClipBadEvent
public import FixedProof.CutoffWeightedResidual
public import FixedProof.CutoffCentralData
public import FixedProof.LocationCutoffProjection

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1800000 in
/-- Lemma 62(d), including the repaired order of quantifiers in R62. -/
theorem range_three_lemma62d {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) : RangeThree62D r ξ := by
  obtain ⟨Cnorm, δ₁, Cnorm0, δ10, norm⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨Cmax, Td, γd, Cmax0, γd0, loc⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨Cf, Tf, γf, Cf0, γf0, defect⟩ := location_at_cut hr hξ0 hξ1 (ε := 1) one_pos
  obtain ⟨Ta, γa, a₀, γa0, a00, atom⟩ := original_cut_atom_lower hr hξ0
  obtain ⟨γg, γg0, geom⟩ := long_clip_at_cut hr
  obtain ⟨Tw, Tw0, width⟩ := Locate.pow64_of_log hξ0
  let C := max Cnorm Cmax
  have C0 : 0 < C := Cnorm0.trans_le (le_max_left _ _)
  let R := 500 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + (4 * (r : ℝ) + 500 * r ^ 2)
  let A := 8 * Cf * Real.exp R / a₀
  have A0 : 0 < A := by dsimp [A]; positivity
  let M := max 1 ((2 : ℝ) ^ 4 * (4 * momC 4) * C ^ 4)
  have M0 : 0 < M := one_pos.trans_le (le_max_left _ _)
  let C₀ : ℝ := 1 + 6 * r + (4 * (r : ℝ) + 500 * r ^ 2)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  refine ⟨C₀, δ₁, by dsimp [C₀]; positivity, δ10, ?_⟩
  intro C₁ exponent δ₀ δ00 δsmall
  have rate : 6 * (r : ℝ) + (4 * (r : ℝ) + 500 * r ^ 2) ≤ C₁ := by dsimp [C₀] at exponent; linarith
  have C₁one : 1 ≤ C₁ := by
    have h : 1 ≤ C₀ := by dsimp [C₀]; linarith only [r0, sq_nonneg (r : ℝ)]
    exact h.trans exponent
  obtain ⟨Tn, γn, γn0, projection⟩ := norm δ₀ δ00 δsmall 1 one_pos
  obtain ⟨γs, γs0, trans⟩ := Cut.trans_spec hr δ00 one_pos le_rfl
  refine ⟨161 + 48 * (4096 * C ^ 2) + 8 * A, by positivity, ?_⟩
  intro δ hδ band q
  let Q := max q 8
  let E := longClipBandConstant r Q C δ
  have E0 : 0 < E := longClipBandConstant_pos C0 hδ
  let H := max (max 2 (2 / δ)) (1 + 16 * M * E)
  have H0 : 0 < H := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let T := max (max (max Tn Td) (max Ta Tf)) (max Tw 1)
  let γ := min (min (min γn γd) (min γa γf)) (min (min γs γg) (1 / H))
  refine ⟨E, T, γ, E0, lt_min (lt_min (lt_min γn0 γd0) (lt_min γa0 γf0))
    (lt_min (lt_min γs0 γg0) (by positivity)), ?_⟩
  intro x K₀ m K η hT hlog hw hmn hη cut L P c cross f y e
  have Tl := (le_max_left _ _).trans hT
  have Tr := (le_max_right _ _).trans hT
  have T₁ := (le_max_left _ _).trans Tl
  have T₂ := (le_max_right _ _).trans Tl
  have ηl := hη.trans (min_le_left _ _)
  have ηr := hη.trans (min_le_right _ _)
  have η₁ := ηl.trans (min_le_left _ _)
  have η₂ := ηl.trans (min_le_right _ _)
  have η₃ := ηr.trans (min_le_left _ _)
  have P0 : 0 < P := cut.P0
  have HP : H ≤ P := le_of_one_div_le_one_div P0 (cut.P_inv_le.trans (ηr.trans (min_le_right _ _)))
  have P2 : 2 ≤ P := ((le_max_left _ _).trans (le_max_left _ _)).trans HP
  have P1 : 1 ≤ P := by linarith
  have D2 : 2 ≤ δ * P := by
    have hh := (le_max_right _ _).trans ((le_max_left _ _).trans HP : max 2 (2 / δ) ≤ P)
    exact (mul_comm P δ ▸ (div_le_iff₀ hδ).mp hh)
  have bigE : 16 * M * E ≤ P ^ 2 := by
    have hh : 1 + 16 * M * E ≤ P := (le_max_right _ _).trans HP
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr P1) P0.le]
  let a := Locate.dir x.d (ind x.F)
  let Δ := lin a (inside x.n m)ᶜ / (x.n - m : ℕ) - lin a (inside x.n m) / (m : ℝ)
  let ℓ := (x.d : ℝ) * (m / x.n : ℝ) - K
  let Z := fun σ => lin c (chain m x.d σ K)
  let W := fun σ => Curved.weight (lam r x.n m) (y σ) * Real.exp (-C₁ * |y σ|)
  let B := (r - 1) * L
  have ⟨_, frame, fit, cubic⟩ := geom cut (η₃.trans (min_le_right _ _))
  have ⟨small, watom⟩ := atom x m K η ((le_max_left _ _).trans T₂) hlog (η₂.trans (min_le_left _ _)) cut
  obtain ⟨scale, coords, cent, _, _, _⟩ := loc x K₀ m K η ((le_max_right _ _).trans T₁)
    hlog hw hmn (η₁.trans (min_le_right _ _)) cut
  have co (i : Fin x.n) : |c i| ≤ C := (coords i).trans (le_max_right _ _)
  obtain ⟨_, fdef, _, _⟩ := defect x K₀ m K η ((le_max_right _ _).trans T₂)
    hlog hw hmn (η₂.trans (min_le_right _ _)) cut
  have cs := (projection x K₀ m K η ((le_max_left _ _).trans T₁)
    hlog hw hmn (η₁.trans (min_le_left _ _)) cut).1
  obtain ⟨_, _, sScale, _⟩ := trans cut (η₃.trans (min_le_left _ _))
  let S : ℝ := transition r m x.d K x.F δ₀
  have SP : S ≤ P := by
    have w := (mul_le_mul_of_nonneg_left cut.P_le_HH (show 0 ≤ S by positivity)).trans sScale
    change S * (1 / P) ≤ 1 at w
    rwa [mul_one_div, div_le_one P0] at w
  have cP : √(normSq c) ≤ C * P := (cs.trans (mul_le_mul_of_nonneg_left SP Cnorm0.le)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) P0.le)
  have cSq : normSq c ≤ C ^ 2 * m := by
    have h := (Real.sqrt_le_left (show 0 ≤ C * P by positivity)).mp cP
    rwa [mul_pow, Real.sq_sqrt cut.m0'.le] at h
  have total : ∑ i, a i = 0 := by
    dsimp [a, Locate.dir]
    rw [← sum_div, Locate.sum_cen _ x.n_pos, zero_div]
  have eP : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  have P8 (k : ℕ) (hk : k ≤ Q) : E / P ^ Q ≤ E / P ^ k :=
    div_le_div_of_nonneg_left E0.le (by positivity) (pow_le_pow_right₀ P1 hk)
  have tails := long_clip_bad_events cut hδ C0 band cent co cP Q frame fit P2 D2 cross
  refine ⟨tails.1.trans (P8 q (le_max_left _ _)), ?_⟩
  have R4 : (x.t : ℝ) ^ 4 ≤ x.w :=
    (pow_le_pow_right₀ ((le_max_right _ _).trans Tr) (by norm_num : (4 : ℕ) ≤ 64)).trans
      (width x.t x.w ((le_max_left _ _).trans Tr) x.w_pos hlog)
  have tP : (x.t : ℝ) ^ 2 ≤ 2 * P := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_pow, eP]
    norm_num
    linarith only [R4, (range_two_width cut).1, x.w_pos]
  have off := cut_offset_correction cut
  have ell2 : ℓ ^ 2 ≤ 2 * P := (pow_le_pow_left₀ off.1 off.2 2).trans tP
  have bigW : P ≤ 2 * √x.w := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [eP, mul_pow, Real.sq_sqrt x.w_pos.le]
    norm_num
    linarith only [(range_two_width cut).2, x.w_pos]
  let G := (1 / 4) * weight x.n x.d m K *
    Real.exp (-(500 * (r : ℝ) ^ 2 + lam r x.n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)))
  have gam : a₀ / (4 * P) * Real.exp (-R) ≤ G := by
    have ra : -R ≤ -(500 * (r : ℝ) ^ 2 + lam r x.n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)) := by
      dsimp [R]
      linarith only [cut.lam_le]
    dsimp [G]
    have wa : a₀ / (4 * P) ≤ (1 / 4) * weight x.n x.d m K := by
      calc
        _ = (1 / 4) * (a₀ / P) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left watom (by norm_num)
    exact mul_le_mul wa (Real.exp_le_exp.mpr ra) (Real.exp_pos _).le (mul_nonneg (by norm_num) (weight_nonneg _ _ _ _))
  have defG : Locate.E x.d (Locate.famD x.F a) ≤ A * G := by
    have H := mul_le_mul_of_nonneg_left gam A0.le
    have expE : A * (a₀ / (4 * P) * Real.exp (-R)) = 2 * Cf / P := by
      dsimp [A]
      rw [Real.exp_neg]
      field_simp [a00.ne', P0.ne', (Real.exp_pos R).ne']
      ring
    rw [expE] at H
    refine fdef.trans (le_trans ?_ H)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr x.w_pos) P0]
    nlinarith only [mul_le_mul_of_nonneg_left bigW Cf0.le]
  have boundZ : avg x.n m (fun σ => |Z σ| ^ 4) ≤ M * P ^ 8 := by
    have k := chain_score_moment (d := x.d) cent K 4 (by norm_num)
    have pp : P ^ 4 ≤ P ^ 8 := pow_le_pow_right₀ P1 (by norm_num)
    have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) cP 4
    have coeff : 0 ≤ (2 : ℝ) ^ 4 * (4 * momC 4) := by have := momC_pos 4; positivity
    refine k.trans ((mul_le_mul_of_nonneg_left a coeff).trans ?_)
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul (le_max_right _ _) pp (by positivity)
    exact M0.le
  have boundT : avg x.n m (fun σ => |(f.cut σ : ℝ)| ^ 4) ≤ M * P ^ 8 := by
    have Bm : (B : ℝ) ≤ m := fit.trans (div_le_self cut.m0'.le (by linarith only [cut.r3]))
    have Lb : (L : ℝ) ≤ B := by
      have e := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
      exact_mod_cast (show L ≤ B from by simpa [B] using e)
    have pt (σ : Equiv.Perm (Fin x.n)) (_ : σ ∈ sides x.n m) : |(f.cut σ : ℝ)| ^ 4 ≤ P ^ 8 := by
      have lo : -(B : ℤ) ≤ f.cut σ := Last.cut_ge _ _ _
      have hi : f.cut σ ≤ (L : ℤ) := Last.cut_le _ (by omega)
      have lo' : -(B : ℝ) ≤ f.cut σ := by exact_mod_cast lo
      have hi' : (f.cut σ : ℝ) ≤ L := by exact_mod_cast hi
      have hh : |(f.cut σ : ℝ)| ≤ P ^ 2 := by
        rw [eP]
        exact (abs_le.mpr ⟨lo', hi'.trans Lb⟩).trans Bm
      exact (pow_le_pow_left₀ (abs_nonneg _) hh 4).trans_eq (by ring)
    exact (avg_mono pt).trans (by rw [avg_const]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  have resid := cutoff_weighted_residual cut frame small fit cubic rate C₁one
    (show 0 ≤ δ * P by positivity) C0 total P1 scale.1 off.1 ell2 cent cSq defG A0.le cross E
    boundT boundZ (tails.2.trans (P8 8 (le_max_right _ _))) bigE
  have changeAvg : P * avg x.n m (fun σ => e σ ^ 2 *
      Real.exp (-(lam r x.n m) * y σ ^ 2 / 2) * Real.exp (-C₁ * |y σ|)) =
      avg x.n m (fun σ => W σ * ((f.cut σ : ℝ) - Z σ) ^ 2) / P := by
    let g := fun σ => W σ * ((f.cut σ : ℝ) - Z σ) ^ 2
    have divAvg : avg x.n m g / P = avg x.n m (fun σ => P⁻¹ * g σ) := by
      rw [avg_mul, div_eq_mul_inv, mul_comm]
    change _ = avg x.n m g / P
    rw [divAvg, ← avg_mul]
    apply avg_congr
    intro σ _
    dsimp only [e, g, W, Curved.weight]
    change P * (((f.cut σ : ℝ) / P - Z σ / P) ^ 2 * _ * _) = _
    field_simp [P0.ne']
  rw [changeAvg, div_le_iff₀ P0]
  exact resid

end Last
