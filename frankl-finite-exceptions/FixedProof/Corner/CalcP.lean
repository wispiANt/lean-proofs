module

public import FixedProof.Corner.CalcSys
public import FixedProof.Corner.CalcAlg2

@[expose] public section

/-! `p = F' / W` for a lattice sum `F` of a regular weight: `p = 1 + Φ/2 + Φ²/12 + small`, with two derivatives. -/
open Finset
namespace Corner

/-- trapezoidal rule on a unit interval -/
theorem trap {f f1 f2 : ℝ → ℝ} {y M : ℝ} (d : ∀ u ∈ Set.Icc (y - 1) y, HasDerivAt f (f1 u) u)
    (d1 : ∀ u ∈ Set.Icc (y - 1) y, HasDerivAt f1 (f2 u) u)
    (hM : ∀ u ∈ Set.Icc (y - 1) y, ∀ v ∈ Set.Icc (y - 1) y, |f2 v - f2 u| ≤ M) :
    |f y - f (y - 1) - (f1 y + f1 (y - 1)) / 2| ≤ M := by
  have hy : y - 1 ∈ Set.Icc (y - 1) y := ⟨le_rfl, by linarith⟩
  have hy' : y ∈ Set.Icc (y - 1) y := ⟨by linarith, le_rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy' y hy')
  have inner : ∀ u ∈ Set.Icc (y - 1) y, |f1 u - f1 (y - 1) - (u - (y - 1)) * f2 u| ≤ M := by
    intro u hu
    have := (convex_Icc (y - 1) u).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => f1 v - f2 u * v)
      (f' := fun v => f2 v - f2 u) (C := M)
      (fun v hv => by
        have hv' : v ∈ Set.Icc (y - 1) y := ⟨hv.1, hv.2.trans hu.2⟩
        simpa using ((d1 v hv').fun_sub ((hasDerivAt_id v).const_mul (f2 u))).hasDerivWithinAt)
      (fun v hv => by rw [Real.norm_eq_abs]; exact hM u hu v ⟨hv.1, hv.2.trans hu.2⟩)
      (Set.left_mem_Icc.2 hu.1) (Set.right_mem_Icc.2 hu.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu.1)] at this
    calc _ = |f1 u - f2 u * u - (f1 (y - 1) - f2 u * (y - 1))| := by congr 1; ring
      _ ≤ M * (u - (y - 1)) := this
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hM0
      _ = M := mul_one M
  have := (convex_Icc (y - 1) y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => f u - (u - (y - 1)) * (f1 u + f1 (y - 1)) / 2)
    (f' := fun u => (f1 u - f1 (y - 1) - (u - (y - 1)) * f2 u) / 2) (C := M)
    (fun u hu => by
      have h1 := ((hasDerivAt_id u).sub_const (y - 1)).fun_mul ((d1 u hu).add_const (f1 (y - 1)))
      refine (((d u hu).fun_sub (h1.div_const 2)).congr_deriv ?_).hasDerivWithinAt
      simp only [id]; ring)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_div, abs_two]; linarith [inner u hu, abs_nonneg (f1 u - f1 (y - 1) - (u - (y - 1)) * f2 u)])
    hy hy'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc _ = |f y - (y - (y - 1)) * (f1 y + f1 (y - 1)) / 2 - (f (y - 1) - (y - 1 - (y - 1)) * (f1 (y - 1) + f1 (y - 1)) / 2)| := by
        congr 1; ring
    _ ≤ _ := this
    _ = M := by rw [sub_sub_cancel, abs_one, mul_one]

section
variable (W Φ Φ1 Φ2 : ℝ → ℝ)
noncomputable def Rr (y : ℝ) : ℝ := Real.exp (-(Real.log (W y) - Real.log (W (y - 1))))
noncomputable def P0 (y : ℝ) : ℝ := 1 + Φ y / 2 + Φ y ^ 2 / 12
noncomputable def E0 (y : ℝ) : ℝ := 1 - Φ y / 2 + Φ y ^ 2 / 12 - Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12)
noncomputable def E1 (y : ℝ) : ℝ := Φ1 y * (-(1 / 2) + Φ y / 6)
  + (Φ y - Φ (y - 1)) * Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12) - Rr W y * Φ1 (y - 1) * (1 / 2 + Φ (y - 1) / 6)
noncomputable def E2 (y : ℝ) : ℝ := Φ2 y * (-(1 / 2) + Φ y / 6) + Φ1 y ^ 2 / 6
  + (Φ1 y - Φ1 (y - 1)) * Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12)
  - (Φ y - Φ (y - 1)) ^ 2 * Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12)
  + 2 * (Φ y - Φ (y - 1)) * Rr W y * Φ1 (y - 1) * (1 / 2 + Φ (y - 1) / 6)
  - Rr W y * Φ2 (y - 1) * (1 / 2 + Φ (y - 1) / 6) - Rr W y * Φ1 (y - 1) ^ 2 / 6
end

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ}

theorem dRr (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ} (hy : y ∈ Set.Ioo A B) (hy1 : y - 1 ∈ Set.Ioo A B) :
    HasDerivAt (Rr W) (-(Φ y - Φ (y - 1)) * Rr W y) y := by
  have h2 : HasDerivAt (fun u => Real.log (W (u - 1))) (Φ (y - 1)) y := by
    simpa using (S.dlog hy1).comp_sub_const y 1
  refine (((S.dlog hy).fun_sub h2).fun_neg.exp).congr_deriv ?_
  rw [Rr]; ring

theorem dE0 (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ} (hy : y ∈ Set.Ioo A B) (hy1 : y - 1 ∈ Set.Ioo A B) :
    HasDerivAt (E0 W Φ) (E1 W Φ Φ1 y) y := by
  have a := S.d1 y hy
  have b : HasDerivAt (fun u => Φ (u - 1)) (Φ1 (y - 1)) y := by simpa using (S.d1 _ hy1).comp_sub_const y 1
  have c := S.dRr hy hy1
  refine ((((a.div_const 2).const_sub 1).fun_add ((a.fun_pow 2).div_const 12)).fun_sub
    (c.fun_mul (((b.div_const 2).const_add 1).fun_add ((b.fun_pow 2).div_const 12)))).congr_deriv ?_
  rw [E1]; norm_num; ring

theorem dE1 (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ} (hy : y ∈ Set.Ioo A B) (hy1 : y - 1 ∈ Set.Ioo A B) :
    HasDerivAt (E1 W Φ Φ1) (E2 W Φ Φ1 Φ2 y) y := by
  have a := S.d1 y hy
  have b : HasDerivAt (fun u => Φ (u - 1)) (Φ1 (y - 1)) y := by simpa using (S.d1 _ hy1).comp_sub_const y 1
  have a1 := S.d2 y hy
  have b1 : HasDerivAt (fun u => Φ1 (u - 1)) (Φ2 (y - 1)) y := by simpa using (S.d2 _ hy1).comp_sub_const y 1
  have c := S.dRr hy hy1
  refine (((a1.fun_mul ((a.div_const 6).const_add (-(1 / 2)))).fun_add
    (((a.fun_sub b).fun_mul c).fun_mul (((b.div_const 2).const_add 1).fun_add ((b.fun_pow 2).div_const 12)))).fun_sub
    ((c.fun_mul b1).fun_mul ((b.div_const 6).const_add (1 / 2)))).congr_deriv ?_
  rw [E2]; norm_num; ring

theorem ar1 {C K h w : ℝ} (hC : 1 ≤ C) (hK : 0 < K) (hh : 0 < h) (hw : 0 < w) :
    C / w * (K * (h ^ 3 + 1 / w)) + 2 * C / w ^ 2 * 2 + C / w ^ 2 * 1
      ≤ 20 * C ^ 2 * (K + 1) * (h ^ 3 / w + 1 / w ^ 2) := by
  have e : C / w * (K * (h ^ 3 + 1 / w)) + 2 * C / w ^ 2 * 2 + C / w ^ 2 * 1
      = C * K * (h ^ 3 / w + 1 / w ^ 2) + 5 * C * (1 / w ^ 2) := by field_simp; ring
  rw [e]
  have q : 0 ≤ h ^ 3 / w := by positivity
  have q2 : 0 ≤ 1 / w ^ 2 := by positivity
  generalize h ^ 3 / w = a at *; generalize 1 / w ^ 2 = b at *
  have c2 : C ≤ C ^ 2 := by nlinarith
  have k1 : C * K * (a + b) ≤ C ^ 2 * K * (a + b) := by gcongr
  have k2 : C * b ≤ C ^ 2 * b := by gcongr
  have k3 : 0 ≤ C ^ 2 * K * (a + b) := by positivity
  have k4 : 0 ≤ C ^ 2 * a := by positivity
  have k5 : 0 ≤ C ^ 2 * b := by positivity
  linarith

theorem ar2 {C K h w : ℝ} (hC : 1 ≤ C) (hK : 0 < K) (hh : 0 < h) (h1 : h ≤ 1) (hw : 0 < w) :
    C / w ^ 2 * (K * (h ^ 3 + 1 / w)) + C / w ^ 3 * 2 + C / w ^ 3 * 1 + (C / w) ^ 2 * (K * (h ^ 2 + 1 / w))
          + (2 * C / w ^ 2 * (2 * C / w) * 2
          + 2 * (C / w * (C / w ^ 2) + 2 * C / w ^ 2 * (C / w)) * 1 + C / w ^ 2 * (2 * C / w) * 1)
      ≤ 20 * C ^ 2 * (K + 1) * (h ^ 2 / w ^ 2 + 1 / w ^ 3) := by
  have e : C / w ^ 2 * (K * (h ^ 3 + 1 / w)) + C / w ^ 3 * 2 + C / w ^ 3 * 1 + (C / w) ^ 2 * (K * (h ^ 2 + 1 / w))
          + (2 * C / w ^ 2 * (2 * C / w) * 2
          + 2 * (C / w * (C / w ^ 2) + 2 * C / w ^ 2 * (C / w)) * 1 + C / w ^ 2 * (2 * C / w) * 1)
      = C * K * (h ^ 3 / w ^ 2 + 1 / w ^ 3) + C ^ 2 * K * (h ^ 2 / w ^ 2 + 1 / w ^ 3) + (3 * C + 16 * C ^ 2) * (1 / w ^ 3) := by
    field_simp; ring
  rw [e]
  have q : 0 ≤ h ^ 2 / w ^ 2 := by positivity
  have q1 : 0 ≤ h ^ 3 / w ^ 2 := by positivity
  have q3 : h ^ 3 / w ^ 2 ≤ h ^ 2 / w ^ 2 := by
    gcongr ?_ / _; exact pow_le_pow_of_le_one hh.le h1 (by norm_num)
  have q2 : 0 ≤ 1 / w ^ 3 := by positivity
  generalize h ^ 3 / w ^ 2 = a at *; generalize 1 / w ^ 3 = b at *; generalize h ^ 2 / w ^ 2 = c at *
  have c2 : C ≤ C ^ 2 := by nlinarith
  have k1 : C * K * (a + b) ≤ C ^ 2 * K * (c + b) := by gcongr
  have k2 : C * b ≤ C ^ 2 * b := by gcongr
  have k3 : 0 ≤ C ^ 2 * K * (c + b) := by positivity
  have k4 : 0 ≤ C ^ 2 * c := by positivity
  have k5 : 0 ≤ C ^ 2 * b := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- sizes of `E0`, `E1`, `E2` -/
theorem E_bounds (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → 4 * C * h ≤ 1 → ∀ y, y ∈ Set.Ioo A B → y - 1 ∈ Set.Ioo A B →
    |E0 W Φ y| ≤ K * (h ^ 4 + h / w) ∧ |E1 W Φ Φ1 y| ≤ K * (h ^ 3 / w + 1 / w ^ 2) ∧
    |E2 W Φ Φ1 Φ2 y| ≤ K * (h ^ 2 / w ^ 2 + 1 / w ^ 3) := by
  obtain ⟨K, hK, H⟩ := alg_all C hC
  have hC0 : 0 < C := by linarith
  refine ⟨20 * C ^ 2 * (K + 1), by nlinarith [mul_pos (pow_pos hC0 2) hK, one_le_pow₀ hC (n := 2)],
    fun h w t A B W Φ Φ1 Φ2 Φ3 S hCh y hy hy1 => ?_⟩
  have hw := S.w0; have hh := S.h0
  have sub : ∀ u ∈ Set.Icc (y - 1) y, u ∈ Set.Ioo A B := fun u hu => ⟨by linarith [hy1.1, hu.1], by linarith [hy.2, hu.2]⟩
  have hv : (0:ℝ) < 1 / w := by positivity
  have L1 : ∀ u ∈ Set.Icc (y - 1) y, ∀ v ∈ Set.Icc (y - 1) y, |Φ1 v - Φ1 u| ≤ C / w ^ 2 := by
    intro u hu v hv
    have hp : 0 ≤ C / w ^ 2 := by positivity
    rcases le_total u v with huv | huv
    · exact (S.dPhi1 (sub u hu) (sub v hv) huv).trans (mul_le_of_le_one_right hp (by linarith [hu.1, hv.2]))
    · rw [abs_sub_comm]
      exact (S.dPhi1 (sub v hv) (sub u hu) huv).trans (mul_le_of_le_one_right hp (by linarith [hv.1, hu.2]))
  have L2 : ∀ u ∈ Set.Icc (y - 1) y, ∀ v ∈ Set.Icc (y - 1) y, |Φ2 v - Φ2 u| ≤ C / w ^ 3 := by
    intro u hu v hv
    have hp : 0 ≤ C / w ^ 3 := by positivity
    rcases le_total u v with huv | huv
    · exact (S.dPhi2 (sub u hu) (sub v hv) huv).trans (mul_le_of_le_one_right hp (by linarith [hu.1, hv.2]))
    · rw [abs_sub_comm]
      exact (S.dPhi2 (sub v hv) (sub u hu) huv).trans (mul_le_of_le_one_right hp (by linarith [hv.1, hu.2]))
  have m0 : y ∈ Set.Icc (y - 1) y := ⟨by linarith, le_rfl⟩
  have m1 : y - 1 ∈ Set.Icc (y - 1) y := ⟨le_rfl, by linarith⟩
  have t1 := trap (f := fun u => Real.log (W u)) (fun u hu => S.dlog (sub u hu)) (fun u hu => S.d1 u (sub u hu)) L1
  have t2 := trap (fun u hu => S.d1 u (sub u hu)) (fun u hu => S.d2 u (sub u hu)) L2
  have hX : |Φ y| ≤ C * h := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo y hy))]; exact S.hi y hy
  have hY : |Φ (y - 1)| ≤ C * h := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo _ hy1))]; exact S.hi _ hy1
  have hXY : |Φ y - Φ (y - 1)| ≤ C / w := by
    have := S.dPhi hy1 hy (by linarith); rwa [sub_sub_cancel, mul_one] at this
  obtain ⟨h0, h1, h2⟩ := H h w (Φ y) (Φ (y - 1)) (Real.log (W y) - Real.log (W (y - 1))) hh hCh S.w1 S.wh hX hXY t1
  have eR : Real.exp (-(Real.log (W y) - Real.log (W (y - 1)))) = Rr W y := rfl
  rw [eR] at h0 h1 h2
  have hR0 : 0 < Rr W y := Real.exp_pos _
  have hR1 : Rr W y ≤ 1 := Real.exp_le_one_iff.2 (by
    have := S.log_lo hy1 hy (by linarith)
    have h3 : 0 ≤ h / C := by positivity
    nlinarith)
  have hCh4 : C * h ≤ 1 / 4 := by linarith
  have aX := abs_le.1 hX; have aY := abs_le.1 hY
  -- the factors
  set b := Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12) with hb
  set c := Rr W y * (1 / 2 + Φ (y - 1) / 6) with hc
  have hb1 : |b| ≤ 2 := by
    rw [hb, abs_mul, abs_of_pos hR0]
    have : |1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 * 2 := mul_le_mul hR1 this (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hc1 : |c| ≤ 1 := by
    rw [hc, abs_mul, abs_of_pos hR0]
    have : |1 / 2 + Φ (y - 1) / 6| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 * 1 := mul_le_mul hR1 this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hK' : K ≤ 20 * C ^ 2 * (K + 1) := by
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC
    nlinarith [mul_nonneg (sub_nonneg.2 this) hK.le]
  have dY : |Φ1 (y - 1) - Φ1 y| ≤ C / w ^ 2 := L1 y m0 _ m1
  have dY2 : |Φ2 (y - 1) - Φ2 y| ≤ C / w ^ 3 := L2 y m0 _ m1
  have dT : |Φ y - Φ (y - 1) - Φ1 y| ≤ 2 * C / w ^ 2 := by
    have e : Φ y - Φ (y - 1) - Φ1 y = (Φ y - Φ (y - 1) - (Φ1 y + Φ1 (y - 1)) / 2) + (Φ1 (y - 1) - Φ1 y) / 2 := by ring
    have e2 : C / w ^ 3 ≤ C / w ^ 2 := by
      gcongr C / ?_; exact pow_le_pow_right₀ S.w1 (by norm_num)
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have : 2 * C / w ^ 2 = C / w ^ 2 + C / w ^ 2 := by ring
    have : 0 ≤ C / w ^ 2 := by positivity
    linarith
  have dT2 : |Φ1 y - Φ1 (y - 1) - Φ2 y| ≤ C / w ^ 3 := by
    have := S.mvt (f := fun u => Φ1 u - Φ2 y * u) (f' := fun u => Φ2 u - Φ2 y) (K := C / w ^ 3)
      (fun u hu => by simpa using (S.d2 u hu).fun_sub ((hasDerivAt_id u).const_mul (Φ2 y))) hy1 hy
      (fun u hu => L2 y m0 u hu) (by linarith)
    calc _ = |Φ1 y - Φ2 y * y - (Φ1 (y - 1) - Φ2 y * (y - 1))| := by congr 1; ring
      _ ≤ _ := this
      _ = _ := by ring
  have B1 := S.b1 y hy; have B2 := S.b2 y hy; have B1' := S.b1 _ hy1
  have hh1 : h ≤ 1 := S.h1
  clear_value b c
  clear H t1 t2 L1 L2 sub aX aY
  refine ⟨?_, ?_, ?_⟩
  · have e : E0 W Φ y = 1 - Φ y / 2 + Φ y ^ 2 / 12 - b := by rw [E0, hb]
    rw [e]
    exact h0.trans (mul_le_mul_of_nonneg_right hK' (by positivity))
  · have e : E1 W Φ Φ1 y = Φ1 y * (-(1 / 2) + Φ y / 6 + b - c) + (Φ y - Φ (y - 1) - Φ1 y) * b
        - (Φ1 (y - 1) - Φ1 y) * c := by rw [E1, hb, hc]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul]
    calc |Φ1 y| * |-(1 / 2) + Φ y / 6 + b - c| + |Φ y - Φ (y - 1) - Φ1 y| * |b| + |Φ1 (y - 1) - Φ1 y| * |c|
        ≤ C / w * (K * (h ^ 3 + 1 / w)) + 2 * C / w ^ 2 * 2 + C / w ^ 2 * 1 := by gcongr
      _ ≤ _ := ar1 hC hK hh hw
  · set T1 := Φ y - Φ (y - 1) with hT1
    have e : E2 W Φ Φ1 Φ2 y = Φ2 y * (-(1 / 2) + Φ y / 6 + b - c) + (Φ1 y - Φ1 (y - 1) - Φ2 y) * b
        - (Φ2 (y - 1) - Φ2 y) * c + Φ1 y ^ 2 * (1 / 6 - b + 2 * c - Rr W y / 6)
        + (-((T1 - Φ1 y) * (T1 + Φ1 y)) * b + 2 * (T1 * (Φ1 (y - 1) - Φ1 y) + (T1 - Φ1 y) * Φ1 y) * c
          - (Φ1 (y - 1) - Φ1 y) * (Φ1 (y - 1) + Φ1 y) * (Rr W y / 6)) := by rw [E2, hb, hc]; ring
    have h2' : |1 / 6 - b + 2 * c - Rr W y / 6| ≤ K * (h ^ 2 + 1 / w) := by
      refine (le_of_eq ?_).trans h2; congr 1; rw [hb, hc]; ring
    have h1' : |-(1 / 2) + Φ y / 6 + b - c| ≤ K * (h ^ 3 + 1 / w) := h1
    have z1 : |T1 + Φ1 y| ≤ 2 * C / w := (abs_add_le _ _).trans (by
      have : 2 * C / w = C / w + C / w := by ring
      linarith)
    have z2 : |Φ1 (y - 1) + Φ1 y| ≤ 2 * C / w := (abs_add_le _ _).trans (by
      have : 2 * C / w = C / w + C / w := by ring
      linarith)
    have z3 : |T1 * (Φ1 (y - 1) - Φ1 y) + (T1 - Φ1 y) * Φ1 y| ≤ C / w * (C / w ^ 2) + 2 * C / w ^ 2 * (C / w) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    have z4 : |Rr W y / 6| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
    have z5 : |Φ1 y ^ 2| ≤ (C / w) ^ 2 := by rw [abs_pow]; gcongr
    have last : |-((T1 - Φ1 y) * (T1 + Φ1 y)) * b + 2 * (T1 * (Φ1 (y - 1) - Φ1 y) + (T1 - Φ1 y) * Φ1 y) * c
          - (Φ1 (y - 1) - Φ1 y) * (Φ1 (y - 1) + Φ1 y) * (Rr W y / 6)|
        ≤ 2 * C / w ^ 2 * (2 * C / w) * 2 + 2 * (C / w * (C / w ^ 2) + 2 * C / w ^ 2 * (C / w)) * 1
          + C / w ^ 2 * (2 * C / w) * 1 := by
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_neg, abs_mul]; gcongr
      · rw [abs_mul, abs_mul, abs_two]; gcongr
      · rw [abs_mul, abs_mul]; gcongr
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) last).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    calc |Φ2 y| * |-(1 / 2) + Φ y / 6 + b - c| + |Φ1 y - Φ1 (y - 1) - Φ2 y| * |b| + |Φ2 (y - 1) - Φ2 y| * |c|
          + |Φ1 y ^ 2| * |1 / 6 - b + 2 * c - Rr W y / 6| + (2 * C / w ^ 2 * (2 * C / w) * 2
          + 2 * (C / w * (C / w ^ 2) + 2 * C / w ^ 2 * (C / w)) * 1 + C / w ^ 2 * (2 * C / w) * 1)
        ≤ C / w ^ 2 * (K * (h ^ 3 + 1 / w)) + C / w ^ 3 * 2 + C / w ^ 3 * 1 + (C / w) ^ 2 * (K * (h ^ 2 + 1 / w))
          + (2 * C / w ^ 2 * (2 * C / w) * 2
          + 2 * (C / w * (C / w ^ 2) + 2 * C / w ^ 2 * (C / w)) * 1 + C / w ^ 2 * (2 * C / w) * 1) := by gcongr
      _ ≤ _ := ar2 hC hK hh hh1 hw

end Sys
end Corner
