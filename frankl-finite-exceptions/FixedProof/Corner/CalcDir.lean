module

public import FixedProof.Corner.CalcRb

@[expose] public section

/-! Change of `pf` when the weight changes: `Δ pf = ΔΦ/2 + O(e δ₁ + δ₂/h)`, by geometric interpolation of the weights. -/
open Finset
namespace Corner

/-- geometric interpolation -/
noncomputable def gi (τ : ℝ) (W V : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp ((1 - τ) * Real.log (W y) + τ * Real.log (V y))
noncomputable def li (τ : ℝ) (f g : ℝ → ℝ) (y : ℝ) : ℝ := (1 - τ) * f y + τ * g y

theorem li_abs {τ a b K : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (ha : |a| ≤ K) (hb : |b| ≤ K) : |(1 - τ) * a + τ * b| ≤ K := by
  have a1 := abs_le.1 ha; have b1 := abs_le.1 hb
  rw [abs_le]; constructor <;> nlinarith

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 V Ψ Ψ1 Ψ2 Ψ3 : ℝ → ℝ}

theorem interp (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) (T : Sys C h w t A B V Ψ Ψ1 Ψ2 Ψ3) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Sys C h w t A B (gi τ W V) (li τ Φ Ψ) (li τ Φ1 Ψ1) (li τ Φ2 Ψ2) (li τ Φ3 Ψ3) where
  C1 := S.C1
  h0 := S.h0
  h1 := S.h1
  w1 := S.w1
  wh := S.wh
  tail := S.tail
  pos y _ := Real.exp_pos _
  dW y hy := by
    refine (((S.dlog hy).const_mul (1 - τ)).fun_add ((T.dlog hy).const_mul τ)).exp.congr_deriv ?_
    rw [li, gi, mul_comm]
  d1 y hy := ((S.d1 y hy).const_mul _).fun_add ((T.d1 y hy).const_mul _)
  d2 y hy := ((S.d2 y hy).const_mul _).fun_add ((T.d2 y hy).const_mul _)
  d3 y hy := ((S.d3 y hy).const_mul _).fun_add ((T.d3 y hy).const_mul _)
  lo y hy := by have a := S.lo y hy; have b := T.lo y hy; rw [li]; nlinarith
  hi y hy := by have a := S.hi y hy; have b := T.hi y hy; rw [li]; nlinarith
  neg y hy := by have a := S.neg y hy; have b := T.neg y hy; rw [li]; nlinarith
  b1 y hy := li_abs h0 h1 (S.b1 y hy) (T.b1 y hy)
  b2 y hy := li_abs h0 h1 (S.b2 y hy) (T.b2 y hy)
  b3 y hy := li_abs h0 h1 (S.b3 y hy) (T.b3 y hy)

theorem A1_bound (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → 4 * C * h ≤ 1 → ∀ y, y ∈ Set.Ioo A B → y - 1 ∈ Set.Ioo A B →
    |-(1 / 2) + Φ y / 6 + Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12) - Rr W y * (1 / 2 + Φ (y - 1) / 6)|
      ≤ K * (h ^ 3 + 1 / w) ∧ |Rr W y * (1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12)| ≤ 2 ∧
    |Rr W y * (1 / 2 + Φ (y - 1) / 6)| ≤ 1 := by
  obtain ⟨K, hK, H⟩ := alg_all C hC
  have hC0 : 0 < C := by linarith
  refine ⟨K + 1, by linarith, fun h w t A B W Φ Φ1 Φ2 Φ3 S hCh y hy hy1 => ?_⟩
  have hw := S.w0; have hh := S.h0
  have sub : ∀ u ∈ Set.Icc (y - 1) y, u ∈ Set.Ioo A B := fun u hu => ⟨by linarith [hy1.1, hu.1], by linarith [hy.2, hu.2]⟩
  have L1 : ∀ u ∈ Set.Icc (y - 1) y, ∀ v ∈ Set.Icc (y - 1) y, |Φ1 v - Φ1 u| ≤ C / w ^ 2 := by
    intro u hu v hv
    have hp : 0 ≤ C / w ^ 2 := by positivity
    rcases le_total u v with huv | huv
    · exact (S.dPhi1 (sub u hu) (sub v hv) huv).trans (mul_le_of_le_one_right hp (by linarith [hu.1, hv.2]))
    · rw [abs_sub_comm]
      exact (S.dPhi1 (sub v hv) (sub u hu) huv).trans (mul_le_of_le_one_right hp (by linarith [hv.1, hu.2]))
  have t1 := trap (f := fun u => Real.log (W u)) (fun u hu => S.dlog (sub u hu)) (fun u hu => S.d1 u (sub u hu)) L1
  have hX : |Φ y| ≤ C * h := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo y hy))]; exact S.hi y hy
  have hY : |Φ (y - 1)| ≤ C * h := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo _ hy1))]; exact S.hi _ hy1
  have hXY : |Φ y - Φ (y - 1)| ≤ C / w := by
    have := S.dPhi hy1 hy (by linarith); rwa [sub_sub_cancel, mul_one] at this
  obtain ⟨-, h1, -⟩ := H h w (Φ y) (Φ (y - 1)) (Real.log (W y) - Real.log (W (y - 1))) hh hCh S.w1 S.wh hX hXY t1
  have eR : Real.exp (-(Real.log (W y) - Real.log (W (y - 1)))) = Rr W y := rfl
  rw [eR] at h1
  have hR0 : 0 < Rr W y := Real.exp_pos _
  have hR1 : Rr W y ≤ 1 := Real.exp_le_one_iff.2 (by
    have := S.log_lo hy1 hy (by linarith)
    have h3 : 0 ≤ h / C := by positivity
    nlinarith)
  have hCh4 : C * h ≤ 1 / 4 := by linarith
  have aY := abs_le.1 hY
  refine ⟨h1.trans (by gcongr; linarith), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hR0]
    have : |1 + Φ (y - 1) / 2 + Φ (y - 1) ^ 2 / 12| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 * 2 := mul_le_mul hR1 this (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  · rw [abs_mul, abs_of_pos hR0]
    have : |1 / 2 + Φ (y - 1) / 6| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 * 1 := mul_le_mul hR1 this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end Sys

section
variable (t : ℕ) (W Φ V Ψ : ℝ → ℝ) (τ : ℝ)
/-- `log V - log W` -/
noncomputable def lr (y : ℝ) : ℝ := Real.log (V y) - Real.log (W y)
noncomputable def Ed (y : ℝ) : ℝ := (Ψ y - Φ y) * (-(1 / 2) + li τ Φ Ψ y / 6)
  + (lr W V y - lr W V (y - 1)) * (Rr (gi τ W V) y * (1 + li τ Φ Ψ (y - 1) / 2 + li τ Φ Ψ (y - 1) ^ 2 / 12))
  - (Ψ (y - 1) - Φ (y - 1)) * (Rr (gi τ W V) y * (1 / 2 + li τ Φ Ψ (y - 1) / 6))
noncomputable def pd (z : ℝ) : ℝ := (Ψ z - Φ z) * (1 / 2 + li τ Φ Ψ z / 6)
  - ∑ l ∈ range (t + 1), om (gi τ W V) z l * ((lr W V (z - l) - lr W V z) * E0 (gi τ W V) (li τ Φ Ψ) (z - l) + Ed W Φ V Ψ τ (z - l))
  - om (gi τ W V) z (t + 1) * ((lr W V (z - (t + 1 : ℕ)) - lr W V z) * P0 (li τ Φ Ψ) (z - (t + 1 : ℕ))
    + (Ψ (z - (t + 1 : ℕ)) - Φ (z - (t + 1 : ℕ))) * (1 / 2 + li τ Φ Ψ (z - (t + 1 : ℕ)) / 6))
end

theorem dli (f g : ℝ → ℝ) (y τ : ℝ) : HasDerivAt (fun τ => li τ f g y) (g y - f y) τ := by
  have h := hasDerivAt_id τ
  refine (((h.const_sub 1).mul_const (f y)).fun_add (h.mul_const (g y))).congr_deriv ?_
  ring

theorem dloggi (W V : ℝ → ℝ) (y τ : ℝ) : HasDerivAt (fun τ => Real.log (gi τ W V y)) (lr W V y) τ := by
  have : (fun τ => Real.log (gi τ W V y)) = fun τ => li τ (fun y => Real.log (W y)) (fun y => Real.log (V y)) y := by
    funext σ; rw [gi, Real.log_exp, li]
  rw [this]; exact dli _ _ y τ

theorem domgi (W V : ℝ → ℝ) (z τ : ℝ) (l : ℕ) :
    HasDerivAt (fun τ => om (gi τ W V) z l) (om (gi τ W V) z l * (lr W V (z - l) - lr W V z)) τ := by
  have e : ∀ τ, om (gi τ W V) z l = Real.exp (Real.log (gi τ W V (z - l)) - Real.log (gi τ W V z)) := fun τ => by
    rw [Real.exp_sub, Real.exp_log (show 0 < gi τ W V _ from Real.exp_pos _),
      Real.exp_log (show 0 < gi τ W V _ from Real.exp_pos _)]; rfl
  simp only [e]
  exact ((dloggi W V _ τ).fun_sub (dloggi W V _ τ)).exp

theorem dRgi (W V : ℝ → ℝ) (y τ : ℝ) :
    HasDerivAt (fun τ => Rr (gi τ W V) y) (-(lr W V y - lr W V (y - 1)) * Rr (gi τ W V) y) τ := by
  refine (((dloggi W V y τ).fun_sub (dloggi W V (y - 1) τ)).fun_neg.exp).congr_deriv ?_
  rw [Rr]; ring

theorem dP0gi (Φ Ψ : ℝ → ℝ) (y τ : ℝ) :
    HasDerivAt (fun τ => P0 (li τ Φ Ψ) y) ((Ψ y - Φ y) * (1 / 2 + li τ Φ Ψ y / 6)) τ := by
  have a := dli Φ Ψ y τ
  refine (((a.div_const 2).const_add 1).fun_add ((a.fun_pow 2).div_const 12)).congr_deriv ?_
  norm_num; ring

theorem dE0gi (W Φ V Ψ : ℝ → ℝ) (y τ : ℝ) :
    HasDerivAt (fun τ => E0 (gi τ W V) (li τ Φ Ψ) y) (Ed W Φ V Ψ τ y) τ := by
  have a := dli Φ Ψ y τ
  have b := dli Φ Ψ (y - 1) τ
  have c := dRgi W V y τ
  refine ((((a.div_const 2).const_sub 1).fun_add ((a.fun_pow 2).div_const 12)).fun_sub
    (c.fun_mul (((b.div_const 2).const_add 1).fun_add ((b.fun_pow 2).div_const 12)))).congr_deriv ?_
  rw [Ed]; norm_num; ring

theorem dpfgi {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 V Ψ Ψ1 Ψ2 Ψ3 : ℝ → ℝ}
    (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) (T : Sys C h w t A B V Ψ Ψ1 Ψ2 Ψ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun τ => pf t (gi τ W V) (li τ Φ Ψ) z) (pd t W Φ V Ψ τ z) (Set.Icc 0 1) τ := by
  have key : HasDerivAt (fun τ => P0 (li τ Φ Ψ) z - ∑ l ∈ range (t + 1), om (gi τ W V) z l * E0 (gi τ W V) (li τ Φ Ψ) (z - l)
      - om (gi τ W V) z (t + 1) * P0 (li τ Φ Ψ) (z - (t + 1 : ℕ))) (pd t W Φ V Ψ τ z) τ := by
    have s1 : HasDerivAt (fun τ => ∑ l ∈ range (t + 1), om (gi τ W V) z l * E0 (gi τ W V) (li τ Φ Ψ) (z - l))
        (∑ l ∈ range (t + 1), om (gi τ W V) z l * ((lr W V (z - l) - lr W V z) * E0 (gi τ W V) (li τ Φ Ψ) (z - l)
          + Ed W Φ V Ψ τ (z - l))) τ := by
      refine HasDerivAt.fun_sum fun l _ => ?_
      refine ((domgi W V z τ l).fun_mul (dE0gi W Φ V Ψ (z - l) τ)).congr_deriv ?_
      ring
    refine (((dP0gi Φ Ψ z τ).fun_sub s1).fun_sub ((domgi W V z τ (t + 1)).fun_mul (dP0gi Φ Ψ _ τ))).congr_deriv ?_
    rw [pd]; ring
  exact key.hasDerivWithinAt.congr (fun σ hσ => (S.interp T hσ.1 hσ.2).pf_eq hz) ((S.interp T hτ.1 hτ.2).pf_eq hz)

theorem gi_zero {W V : ℝ → ℝ} {y : ℝ} (h : 0 < W y) : gi 0 W V y = W y := by rw [gi]; simp [Real.exp_log h]
theorem gi_one {W V : ℝ → ℝ} {y : ℝ} (h : 0 < V y) : gi 1 W V y = V y := by rw [gi]; simp [Real.exp_log h]

theorem rb3 {K h w d1 d2 : ℝ} (hK : 1 ≤ K) (hh : 0 < h) (h1 : h ≤ 1) (hw : 1 ≤ w) (p1 : 0 ≤ d1) (p2 : 0 ≤ d2) :
    (d1 * (K * (h ^ 3 + 1 / w)) + 5 * d2) / h + d1 * (K * (h ^ 4 + h / w)) / h ^ 2 + 0 / h ^ 3
      ≤ 5 * K * (er h w * d1 + d2 / h) := by
  have w0 : 0 < w := by linarith
  have e : (d1 * (K * (h ^ 3 + 1 / w)) + 5 * d2) / h + d1 * (K * (h ^ 4 + h / w)) / h ^ 2 + 0 / h ^ 3
      = 2 * K * d1 * (h ^ 2 + 1 / (w * h)) + 5 * (d2 / h) := by field_simp; ring
  rw [e, er]
  have a : h ^ 2 ≤ h := by nlinarith
  have b : 1 / (w * h) ≤ 1 / (w * h ^ 2) := by gcongr 1 / (_ * ?_)
  have c : 0 ≤ d2 / h := by positivity
  have c0 : 0 ≤ h + 1 / (w * h ^ 2) := by positivity
  calc _ ≤ 5 * K * d1 * (h + 1 / (w * h ^ 2)) + 5 * K * (d2 / h) := by
        gcongr
        · linarith
        · linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem pf_diff (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 V Ψ Ψ1 Ψ2 Ψ3 : ℝ → ℝ)
    (δ₁ δ₂ : ℝ), Sys C h w t A B W Φ Φ1 Φ2 Φ3 → Sys C h w t A B V Ψ Ψ1 Ψ2 Ψ3 → 4 * C * h ≤ 1 → (t : ℝ) ≤ w →
    (∀ y ∈ Set.Ioo A B, |Ψ y - Φ y| ≤ δ₁) → (∀ y ∈ Set.Ioo A B, |Ψ1 y - Φ1 y| ≤ δ₂) →
    ∀ z ∈ Set.Ioo (A + t + 1) B, |pf t V Ψ z - pf t W Φ z - (Ψ z - Φ z) / 2| ≤ K * (er h w * δ₁ + δ₂ / h) := by
  obtain ⟨K1, hK1, HE⟩ := Sys.E_bounds C hC
  obtain ⟨K2, hK2, HA⟩ := Sys.A1_bound C hC
  obtain ⟨M, hM, HM⟩ := moments C hC
  set K := K1 + K2 with hK
  have hKK : 1 ≤ K := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨M * (5 * K) + C + 10, by nlinarith, fun h w t A B W Φ Φ1 Φ2 Φ3 V Ψ Ψ1 Ψ2 Ψ3 δ₁ δ₂ S T hCh htw hd1 hd2 z hz => ?_⟩
  have hh := S.h0; have hw := S.w0; have hh1 := S.h1; have hw1 := S.w1
  have z0 := S.mem_z hz
  have p1 : 0 ≤ δ₁ := (abs_nonneg _).trans (hd1 z z0)
  have p2 : 0 ≤ δ₂ := (abs_nonneg _).trans (hd2 z z0)
  have hhw : 1 / w ≤ h ^ 2 := by rw [div_le_iff₀ hw]; linarith [S.wh]
  have hhw' : 1 / w ≤ h := by nlinarith
  have hE0 : 0 ≤ er h w := by rw [er]; positivity
  have her : h ≤ er h w := by rw [er]; have : (0:ℝ) < 1 / (w * h ^ 2) := by positivity
                              linarith
  -- variation of the logarithm of the quotient
  have lrd : ∀ y ∈ Set.Ioo A B, HasDerivAt (lr W V) (Ψ y - Φ y) y := fun y hy => (T.dlog hy).fun_sub (S.dlog hy)
  have lr1 : ∀ x ∈ Set.Ioo A B, ∀ y ∈ Set.Ioo A B, x ≤ y → |lr W V y - lr W V x| ≤ δ₁ * (y - x) := fun x hx y hy hxy =>
    S.mvt lrd hx hy (fun u hu => hd1 u ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩) hxy
  have key : ∀ τ ∈ Set.Icc (0:ℝ) 1, |pd t W Φ V Ψ τ z - (Ψ z - Φ z) / 2|
      ≤ (M * (5 * K) + C + 10) * (er h w * δ₁ + δ₂ / h) := by
    intro τ hτ
    have I := S.interp T hτ.1 hτ.2
    have zl : ∀ l : ℕ, l ≤ t + 1 → z - l ∈ Set.Ioo A B := fun l hl => I.mem_l hz hl
    have edb : ∀ l ≤ t, |Ed W Φ V Ψ τ (z - l)| ≤ δ₁ * (K * (h ^ 3 + 1 / w)) + 5 * δ₂ := by
      intro l hl
      have y0 := zl l (by omega)
      have y1 : z - l - 1 ∈ Set.Ioo A B := by have := zl (l + 1) (by omega); push_cast at this; rwa [← sub_sub] at this
      generalize z - (l:ℝ) = y at y0 y1
      obtain ⟨a1, a2, a3⟩ := HA h w t A B _ _ _ _ _ I hCh y y0 y1
      have dY : |(Ψ (y - 1) - Φ (y - 1)) - (Ψ y - Φ y)| ≤ δ₂ := by
        have := S.mvt (f := fun u => Ψ u - Φ u) (fun u hu => (T.d1 u hu).fun_sub (S.d1 u hu)) y1 y0
          (fun u hu => hd2 u ⟨by linarith [y1.1, hu.1], by linarith [y0.2, hu.2]⟩) (by linarith)
        rw [sub_sub_cancel, mul_one] at this; rwa [abs_sub_comm]
      have dT : |lr W V y - lr W V (y - 1) - (Ψ y - Φ y)| ≤ δ₂ := by
        have := S.mvt (f := fun u => lr W V u - (Ψ y - Φ y) * u) (f' := fun u => (Ψ u - Φ u) - (Ψ y - Φ y)) (K := δ₂)
          (fun u hu => by simpa using (lrd u hu).fun_sub ((hasDerivAt_id u).const_mul (Ψ y - Φ y))) y1 y0
          (fun u hu => by
            have hu' : u ∈ Set.Ioo A B := ⟨by linarith [y1.1, hu.1], by linarith [y0.2, hu.2]⟩
            have := S.mvt (f := fun u => Ψ u - Φ u) (fun u hu => (T.d1 u hu).fun_sub (S.d1 u hu)) hu' y0
              (fun v hv => hd2 v ⟨by linarith [hu'.1, hv.1], by linarith [y0.2, hv.2]⟩) hu.2
            rw [abs_sub_comm]; exact this.trans (mul_le_of_le_one_right p2 (by linarith [hu.1]))) (by linarith)
        calc _ = |lr W V y - (Ψ y - Φ y) * y - (lr W V (y - 1) - (Ψ y - Φ y) * (y - 1))| := by congr 1; ring
          _ ≤ _ := this
          _ = _ := by ring
      have e0 := hd1 y y0
      generalize hb : Rr (gi τ W V) y * (1 + li τ Φ Ψ (y - 1) / 2 + li τ Φ Ψ (y - 1) ^ 2 / 12) = b at a1 a2
      generalize hc : Rr (gi τ W V) y * (1 / 2 + li τ Φ Ψ (y - 1) / 6) = c at a1 a3
      have e : Ed W Φ V Ψ τ y = (Ψ y - Φ y) * (-(1 / 2) + li τ Φ Ψ y / 6 + b - c)
          + (lr W V y - lr W V (y - 1) - (Ψ y - Φ y)) * b - ((Ψ (y - 1) - Φ (y - 1)) - (Ψ y - Φ y)) * c := by
        rw [Ed, hb, hc]; ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_mul, abs_mul]
      have q : K2 * (h ^ 3 + 1 / w) ≤ K * (h ^ 3 + 1 / w) := by gcongr; linarith
      calc _ ≤ δ₁ * (K * (h ^ 3 + 1 / w)) + δ₂ * 2 + δ₂ * 1 := by gcongr; exact a1.trans q
        _ ≤ _ := by linarith
    have s := HM h w t A B _ _ _ _ _ I z hz (fun l => (lr W V (z - l) - lr W V z) * E0 (gi τ W V) (li τ Φ Ψ) (z - l)
        + Ed W Φ V Ψ τ (z - l)) (δ₁ * (K * (h ^ 3 + 1 / w)) + 5 * δ₂) (δ₁ * (K * (h ^ 4 + h / w))) 0 (by positivity)
        (by positivity) le_rfl (fun l hl => by
          have q0 := (HE h w t A B _ _ _ _ _ I hCh (z - l) (zl l (by omega)) (by
            have := zl (l + 1) (by omega); push_cast at this; rwa [← sub_sub] at this)).1
          have q1 := lr1 _ (zl l (by omega)) z z0 (by linarith [Nat.cast_nonneg (α := ℝ) l])
          rw [sub_sub_cancel, abs_sub_comm] at q1
          have q2 : K1 * (h ^ 4 + h / w) ≤ K * (h ^ 4 + h / w) := by gcongr; linarith
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          have := mul_le_mul q1 (q0.trans q2) (abs_nonneg _) (by positivity)
          linarith [edb l hl])
    -- tail
    have T0 := I.om_tail hz
    have T1 := I.om_pos hz (le_refl (t + 1))
    have iw : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
    have iw0 : 0 < w⁻¹ := by positivity
    have T3 : om (gi τ W V) z (t + 1) ≤ 1 / w ^ 2 := T0.trans (by
      rw [one_div, ← inv_pow]; exact pow_le_pow_of_le_one iw0.le iw (by norm_num))
    have y0 := zl _ (le_refl (t + 1))
    have q1 := lr1 _ y0 z z0 (by linarith [Nat.cast_nonneg (α := ℝ) (t + 1)])
    rw [sub_sub_cancel, abs_sub_comm] at q1
    have q3 := hd1 _ y0
    set y := z - ((t + 1 : ℕ) : ℝ) with hy
    have q4 : |li τ Φ Ψ y| ≤ 1 / 4 := by
      rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (I.lo y y0))]; linarith [I.hi y y0]
    have q5 : |li τ Φ Ψ z| ≤ C * h := by
      rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (I.lo z z0))]; linarith [I.hi z z0]
    have q6 : |P0 (li τ Φ Ψ) y| ≤ 2 := by
      rw [P0, abs_le]; have := abs_le.1 q4; constructor <;> nlinarith
    have q7 : |1 / 2 + li τ Φ Ψ y / 6| ≤ 1 := by
      rw [abs_le]; have := abs_le.1 q4; constructor <;> linarith
    have tl : |om (gi τ W V) z (t + 1) * ((lr W V y - lr W V z) * P0 (li τ Φ Ψ) y
        + (Ψ y - Φ y) * (1 / 2 + li τ Φ Ψ y / 6))| ≤ 5 * (er h w * δ₁) := by
      rw [abs_mul, abs_of_pos T1]
      have : |(lr W V y - lr W V z) * P0 (li τ Φ Ψ) y + (Ψ y - Φ y) * (1 / 2 + li τ Φ Ψ y / 6)| ≤ δ₁ * (2 * w) * 2 + δ₁ * 1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have : ((t + 1 : ℕ) : ℝ) ≤ 2 * w := by push_cast; linarith
        gcongr
        exact q1.trans (by gcongr)
      calc _ ≤ 1 / w ^ 2 * (δ₁ * (2 * w) * 2 + δ₁ * 1) := by gcongr
        _ ≤ 1 / w ^ 2 * (δ₁ * (2 * w) * 2 + δ₁ * w) := by gcongr
        _ = 5 * (1 / w * δ₁) := by field_simp; ring
        _ ≤ _ := by gcongr; linarith
    have a4 := mul_le_mul_of_nonneg_left (rb3 hKK hh hh1 hw1 p1 p2) (by linarith : 0 ≤ M)
    have a1 : |(Ψ z - Φ z) * (li τ Φ Ψ z / 6)| ≤ C * (er h w * δ₁) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      have x1 : |Ψ z - Φ z| * |li τ Φ Ψ z| ≤ δ₁ * (C * h) := by gcongr; exact hd1 z z0
      have x2 : δ₁ * (C * h) ≤ δ₁ * (C * er h w) := by gcongr
      have x3 : 0 ≤ δ₁ * (C * h) := by positivity
      linarith
    have a5 : 0 ≤ er h w * δ₁ := by positivity
    have a6 : 0 ≤ δ₂ / h := by positivity
    have e : pd t W Φ V Ψ τ z - (Ψ z - Φ z) / 2 = (Ψ z - Φ z) * (li τ Φ Ψ z / 6)
        - (∑ l ∈ range (t + 1), om (gi τ W V) z l * ((lr W V (z - l) - lr W V z) * E0 (gi τ W V) (li τ Φ Ψ) (z - l) + Ed W Φ V Ψ τ (z - l)))
        - om (gi τ W V) z (t + 1) * ((lr W V y - lr W V z) * P0 (li τ Φ Ψ) y
          + (Ψ y - Φ y) * (1 / 2 + li τ Φ Ψ y / 6)) := by rw [pd]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have a7 : 0 ≤ C * (δ₂ / h) := by positivity
    linarith
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => pf t (gi τ W V) (li τ Φ Ψ) z - (Ψ z - Φ z) / 2 * τ) (f' := fun τ => pd t W Φ V Ψ τ z - (Ψ z - Φ z) / 2)
    (C := (M * (5 * K) + C + 10) * (er h w * δ₁ + δ₂ / h))
    (fun τ hτ => by simpa using (dpfgi S T hz hτ).fun_sub (((hasDerivAt_id τ).const_mul ((Ψ z - Φ z) / 2)).hasDerivWithinAt))
    (fun τ hτ => by rw [Real.norm_eq_abs]; exact key τ hτ) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
  have p0 : pf t (gi 0 W V) (li 0 Φ Ψ) z = pf t W Φ z := by
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
    rw [om, om, gi_zero (S.pos _ (S.mem_l hz (by omega))), gi_zero (S.pos _ z0), li]; ring
  have p1 : pf t (gi 1 W V) (li 1 Φ Ψ) z = pf t V Ψ z := by
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
    rw [om, om, gi_one (T.pos _ (S.mem_l hz (by omega))), gi_one (T.pos _ z0), li]; ring
  simp only [p0, p1] at this
  calc _ = |pf t V Ψ z - (Ψ z - Φ z) / 2 * 1 - (pf t W Φ z - (Ψ z - Φ z) / 2 * 0)| := by congr 1; ring
    _ ≤ _ := by simpa using this

end Corner
