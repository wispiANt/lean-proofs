module

public import FixedProof.Corner.CalcSol

@[expose] public section

/-! Comparison of the solutions for two weights. -/
open Finset
namespace Corner

theorem exp_sub_one_le {x : ℝ} (h : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  have h1 := Real.abs_exp_sub_one_sub_id_le h
  have h2 : Real.exp x - 1 = (Real.exp x - 1 - x) + x := by ring
  rw [h2]; refine (abs_add_le _ _).trans ?_
  have h3 : x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith

namespace Cf
theorem kap_crude (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Cf C, ∀ x ∈ Set.Icc (0:ℝ) 1,
    |kap c.t c.W c.Φ c.z x - 1| ≤ K * c.h ∧ |c.W (c.z + x) / c.W c.z - 1| ≤ K * c.h := by
  obtain ⟨K, hK, H⟩ := kap_near C hC
  refine ⟨K + 2 * C, by linarith, fun c x hx => ?_⟩
  have h0 := c.h0
  have hC0 : 0 < C := by linarith
  have l := c.S.lo _ c.hz; have u := c.S.hi _ c.hz
  have p0 : 0 ≤ c.Φ c.z := (div_nonneg h0.le hC0.le).trans l
  constructor
  · have g := (H c x hx).1
    have e : kap c.t c.W c.Φ c.z x - 1 = (kap c.t c.W c.Φ c.z x - (1 + (1 / 2 + x) * c.Φ c.z)) + (1 / 2 + x) * c.Φ c.z := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by linarith [hx.1]) p0)]
    have g1 : (1 / 2 + x) * c.Φ c.z ≤ 2 * (C * c.h) := mul_le_mul (by linarith [hx.2]) u p0 (by norm_num)
    have g2 : K * (c.e * c.h) ≤ K * (1 * c.h) := by gcongr; exact c.e1
    linarith
  · have a1 : |Real.log (c.W (c.z + x)) - Real.log (c.W c.z)| ≤ C * c.h * (c.z + x - c.z) := by
      refine c.S.mvt (f := fun u => Real.log (c.W u)) (fun u hu => c.S.dlog hu) c.hz (c.hy hx) (fun u hu => ?_) (by linarith [hx.1])
      have hu' : u ∈ Set.Ioo c.A c.B := ⟨by linarith [c.hz.1, hu.1], by linarith [(c.hy hx).2, hu.2]⟩
      rw [abs_of_nonneg ((div_nonneg h0.le hC0.le).trans (c.S.lo _ hu'))]; exact c.S.hi _ hu'
    have a2 : |Real.log (c.W (c.z + x)) - Real.log (c.W c.z)| ≤ C * c.h := a1.trans (by
      rw [add_sub_cancel_left]; exact mul_le_of_le_one_right (by positivity) hx.2)
    have hs := c.small
    have a3 := exp_sub_one_le (a2.trans (by linarith))
    rw [Real.exp_sub, Real.exp_log (c.S.pos _ (c.hy hx)), Real.exp_log (c.S.pos _ c.hz)] at a3
    have : 0 ≤ K * c.h := by positivity
    linarith
end Cf

/-- two weights on the same interval -/
structure Tw (C : ℝ) extends Cf C where
  (V Ψ Ψ1 Ψ2 Ψ3 : ℝ → ℝ) (δ₁ δ₂ : ℝ)
  T : Sys C h w t A B V Ψ Ψ1 Ψ2 Ψ3
  tw : (t : ℝ) ≤ w
  dh : δ₁ ≤ h
  d1 : ∀ y ∈ Set.Ioo A B, |Ψ y - Φ y| ≤ δ₁
  d2 : ∀ y ∈ Set.Ioo A B, |Ψ1 y - Φ1 y| ≤ δ₂

namespace Tw
variable {C : ℝ}
/-- the second configuration -/
def snd (c : Tw C) : Cf C := { c.toCf with W := c.V, Φ := c.Ψ, Φ1 := c.Ψ1, Φ2 := c.Ψ2, Φ3 := c.Ψ3, S := c.T }

set_option maxHeartbeats 1000000 in
theorem kap_diff (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Tw C, ∀ x ∈ Set.Icc (0:ℝ) 1,
    |kap c.t c.V c.Ψ c.z x - kap c.t c.W c.Φ c.z x - (1 / 2 + x) * (c.Ψ c.z - c.Φ c.z)| ≤ K * (c.e * c.δ₁ + c.δ₂ / c.h) := by
  obtain ⟨K0, hK0, H0⟩ := Cf.kap_crude C hC
  obtain ⟨K1, hK1, H1⟩ := pf_diff C hC
  refine ⟨20 * K0 + 6 * K1 + 20, by linarith, fun c x hx => ?_⟩
  have a1 := c.e0; have a2 := c.h0; have a3 := c.w0; have a4 := c.he
  have hz := c.hz; have hy := c.hy hx
  have b1 := c.d1 _ hz; have b2 := c.d2 _ hz
  have p1 : 0 ≤ c.δ₁ := (abs_nonneg _).trans b1
  have p2 : 0 ≤ c.δ₂ := (abs_nonneg _).trans b2
  have h1 : c.h ≤ 1 := c.S.h1
  have q2 : c.δ₂ ≤ c.δ₂ / c.h := by rw [le_div_iff₀ a2]; nlinarith
  obtain ⟨-, r1⟩ := H0 c.snd x hx
  obtain ⟨k1, -⟩ := H0 c.toCf x hx
  have r1 : |c.V (c.z + x) / c.V c.z - 1| ≤ K0 * c.h := r1
  have pd := H1 c.h c.w c.t c.A c.B c.W c.Φ c.Φ1 c.Φ2 c.Φ3 c.V c.Ψ c.Ψ1 c.Ψ2 c.Ψ3 c.δ₁ c.δ₂ c.S c.T c.small c.tw c.d1 c.d2
    (c.z + x) (c.hx hx)
  -- change of the difference
  have dd : ∀ u ∈ Set.Icc c.z (c.z + x), |(c.Ψ u - c.Φ u) - (c.Ψ c.z - c.Φ c.z)| ≤ c.δ₂ := fun u hu => by
    have hu' : u ∈ Set.Ioo c.A c.B := ⟨by linarith [hz.1, hu.1], by linarith [hy.2, hu.2]⟩
    refine (c.S.mvt (f := fun u => c.Ψ u - c.Φ u) (fun u hu => (c.T.d1 u hu).fun_sub (c.S.d1 u hu)) hz hu'
      (fun v hv => c.d2 v ⟨by linarith [hz.1, hv.1], by linarith [hu'.2, hv.2]⟩) hu.1).trans ?_
    exact mul_le_of_le_one_right p2 (by linarith [hu.2, hx.2])
  have dd1 := dd (c.z + x) ⟨by linarith [hx.1], le_rfl⟩
  set m := c.Ψ c.z - c.Φ c.z with hm
  set ψ := lr c.W c.V (c.z + x) - lr c.W c.V c.z with hψ
  have lrd : ∀ y ∈ Set.Ioo c.A c.B, HasDerivAt (lr c.W c.V) (c.Ψ y - c.Φ y) y := fun y hy =>
    (c.T.dlog hy).fun_sub (c.S.dlog hy)
  have ψ1 : |ψ - x * m| ≤ c.δ₂ := by
    have := (convex_Icc c.z (c.z + x)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => lr c.W c.V u - m * u)
      (f' := fun u => (c.Ψ u - c.Φ u) - m) (C := c.δ₂)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo c.A c.B := ⟨by linarith [hz.1, hu.1], by linarith [hy.2, hu.2]⟩
        simpa using ((lrd u hu').fun_sub ((hasDerivAt_id u).const_mul m)).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact dd u hu) (Set.left_mem_Icc.2 (by linarith [hx.1])) (Set.right_mem_Icc.2 (by linarith [hx.1]))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hx.1] at this
    calc _ = |lr c.W c.V (c.z + x) - m * (c.z + x) - (lr c.W c.V c.z - m * c.z)| := by congr 1; rw [hψ]; ring
      _ ≤ _ := this
      _ ≤ _ := mul_le_of_le_one_right p2 hx.2
  have ψ2 : |ψ| ≤ c.δ₁ := by
    have := c.S.mvt lrd hz hy (fun u hu => c.d1 u ⟨by linarith [hz.1, hu.1], by linarith [hy.2, hu.2]⟩) (by linarith [hx.1])
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_of_le_one_right p1 hx.2)
  have dh := c.dh
  have ψ3 := Real.abs_exp_sub_one_sub_id_le (x := ψ) (ψ2.trans (dh.trans h1))
  have ψ4 : ψ ^ 2 ≤ c.e * c.δ₁ := by
    rw [← sq_abs]; nlinarith [abs_nonneg ψ]
  have W0 := c.S.pos _ hz; have W1 := c.S.pos _ hy; have V0 := c.T.pos _ hz; have V1 := c.T.pos _ hy
  have rat : c.V (c.z + x) / c.V c.z = c.W (c.z + x) / c.W c.z * Real.exp ψ := by
    rw [hψ, lr, lr, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log W0, Real.exp_log W1, Real.exp_log V0, Real.exp_log V1]
    field_simp
  set P := pf c.t c.V c.Ψ (c.z + x) - pf c.t c.W c.Φ (c.z + x) with hP
  have P1 : |P - m / 2| ≤ K1 * (c.e * c.δ₁ + c.δ₂ / c.h) + c.δ₂ := by
    have e : P - m / 2 = (P - (c.Ψ (c.z + x) - c.Φ (c.z + x)) / 2) + ((c.Ψ (c.z + x) - c.Φ (c.z + x)) - m) / 2 := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have : K1 * (er c.h c.w * c.δ₁ + c.δ₂ / c.h) ≤ K1 * (c.e * c.δ₁ + c.δ₂ / c.h) := by gcongr; exact c.ee
    have := abs_nonneg ((c.Ψ (c.z + x) - c.Φ (c.z + x)) - m)
    linarith
  have key : kap c.t c.V c.Ψ c.z x - kap c.t c.W c.Φ c.z x - (1 / 2 + x) * m
      = (P - m / 2) + P * (c.V (c.z + x) / c.V c.z - 1) + kap c.t c.W c.Φ c.z x * (Real.exp ψ - 1 - ψ)
        + (kap c.t c.W c.Φ c.z x - 1) * ψ + (ψ - x * m) := by
    have e1 : kap c.t c.V c.Ψ c.z x = pf c.t c.V c.Ψ (c.z + x) * (c.V (c.z + x) / c.V c.z) := rfl
    have e2 : kap c.t c.W c.Φ c.z x = pf c.t c.W c.Φ (c.z + x) * (c.W (c.z + x) / c.W c.z) := rfl
    rw [e1, e2, rat, hP]; ring
  set k := kap c.t c.W c.Φ c.z x with hk
  have mb : |m| ≤ c.δ₁ := b1
  have Pb : |P| ≤ |P - m / 2| + c.δ₁ := by
    have e : P = (P - m / 2) + m / 2 := by ring
    calc |P| = |(P - m / 2) + m / 2| := by rw [← e]
      _ ≤ |P - m / 2| + |m / 2| := abs_add_le _ _
      _ ≤ _ := by rw [abs_div, abs_two]; linarith [abs_nonneg m]
  -- bounded quantities
  have r2 : |c.V (c.z + x) / c.V c.z - 1| ≤ 1 := by
    have hs := c.small
    obtain a := c.T.mvt (f := fun u => Real.log (c.V u)) (fun u hu => c.T.dlog hu) hz hy (K := C * c.h) (fun u hu => by
      have hu' : u ∈ Set.Ioo c.A c.B := ⟨by linarith [hz.1, hu.1], by linarith [hy.2, hu.2]⟩
      rw [abs_of_nonneg ((div_nonneg a2.le (by linarith)).trans (c.T.lo _ hu'))]; exact c.T.hi _ hu') (by linarith [hx.1])
    rw [add_sub_cancel_left] at a
    have a' : |Real.log (c.V (c.z + x)) - Real.log (c.V c.z)| ≤ 1 / 4 := a.trans (by
      have : 0 ≤ C * c.h := by positivity
      nlinarith [hx.1, hx.2])
    have a3 := exp_sub_one_le (a'.trans (by norm_num))
    rw [Real.exp_sub, Real.exp_log V1, Real.exp_log V0] at a3
    linarith
  have kb : |k| ≤ 1 + K0 := by
    have : k = (k - 1) + 1 := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_one]; have : K0 * c.h ≤ K0 := mul_le_of_le_one_right (by linarith) h1
    have k1 : |k - 1| ≤ K0 * c.h := k1
    linarith
  rw [key]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_add_le _ _) le_rfl)) le_rfl)) ψ1).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have E0 : 0 ≤ c.e * c.δ₁ := by positivity
  have E1 : 0 ≤ c.δ₂ / c.h := by positivity
  have t1 : |P| * |c.V (c.z + x) / c.V c.z - 1| ≤ |P - m / 2| + K0 * (c.e * c.δ₁) := by
    calc _ ≤ (|P - m / 2| + c.δ₁) * |c.V (c.z + x) / c.V c.z - 1| := by gcongr
      _ = |P - m / 2| * |c.V (c.z + x) / c.V c.z - 1| + c.δ₁ * |c.V (c.z + x) / c.V c.z - 1| := by ring
      _ ≤ |P - m / 2| * 1 + c.δ₁ * (K0 * c.e) := by gcongr; exact r1.trans (by gcongr)
      _ = _ := by ring
  have t2 : |k| * |Real.exp ψ - 1 - ψ| ≤ (1 + K0) * (c.e * c.δ₁) := by gcongr; exact ψ3.trans ψ4
  have t3 : |k - 1| * |ψ| ≤ K0 * (c.e * c.δ₁) := by
    calc _ ≤ (K0 * c.e) * c.δ₁ := by gcongr; exact (show |k - 1| ≤ K0 * c.h from k1).trans (by gcongr)
      _ = _ := by ring
  nlinarith

theorem KK_diff (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Tw C, ∀ x ∈ Set.Icc (0:ℝ) 1,
    |KK c.t c.V c.z x - KK c.t c.W c.z x - (x / 2 + x ^ 2 / 2) * (c.Ψ c.z - c.Φ c.z)| ≤ K * (c.e * c.δ₁ + c.δ₂ / c.h) := by
  obtain ⟨K, hK, H⟩ := kap_diff C hC
  refine ⟨K, hK, fun c x hx => ?_⟩
  have a1 := c.e0; have a2 := c.h0
  have p1 : 0 ≤ c.δ₁ := (abs_nonneg _).trans (c.d1 _ c.hz)
  have p2 : 0 ≤ c.δ₂ := (abs_nonneg _).trans (c.d2 _ c.hz)
  have := mvt0 (G := fun x => KK c.t c.V c.z x - KK c.t c.W c.z x) (p := fun x => (x / 2 + x ^ 2 / 2) * (c.Ψ c.z - c.Φ c.z))
    (p' := fun x => (1 / 2 + x) * (c.Ψ c.z - c.Φ c.z))
    (fun u hu => (c.snd.dKx hu).fun_sub (c.toCf.dKx hu))
    (fun u => by
      refine (((((hasDerivAt_id u).div_const 2).fun_add (((hasDerivAt_pow 2 u)).div_const 2)).mul_const _)).congr_deriv ?_
      norm_num) (by
        have h1 : KK c.t c.V c.z 0 = 0 := c.snd.zeros.1
        have h2 := c.toCf.zeros.1
        simp only [h1, h2, sub_zero]) (by norm_num) (fun u hu => H c u hu) hx
  exact this.trans (mul_le_of_le_one_right (by positivity) hx.2)

set_option maxHeartbeats 1000000 in
theorem sol_alg {K0 K1 E K e' δ Δ h q H G m R J S : ℝ} (hK0 : 1 ≤ K0) (hK1 : 1 ≤ K1) (hE : 1 ≤ E) (F3 : K1 + 2 * E + 2 * K0 * (K1 + 2) ≤ K)
    (a1 : 0 < e') (a2 : 0 < h) (a4 : h ≤ e') (he1 : e' ≤ 1) (p1 : 0 ≤ δ) (E1 : 0 ≤ Δ) (hs : K0 * h ≤ 1 / 2) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hH : H ∈ Set.Icc (0:ℝ) 1) (hHq : |H - q| ≤ E * e') (mb : |m| ≤ δ) (k : |J - (H / 2 + H ^ 2 / 2) * m| ≤ K1 * (e' * δ + Δ))
    (sl : |S - (G - H)| ≤ K0 * h * |G - H|) (eS : S = R - J) :
    |(G - H) - (R - q * (1 + q) / 2 * m)| ≤ K * (e' * (δ + |R|) + Δ) := by
  have hb : |(H / 2 + H ^ 2 / 2) * m| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (by have := hH.1; positivity)]
    have : H / 2 + H ^ 2 / 2 ≤ 1 := by nlinarith [hH.1, hH.2]
    calc _ ≤ 1 * δ := by gcongr
      _ = _ := one_mul _
  have e1 : e' ≤ 1 := he1
  have H0 := hH.1; have H1 := hH.2
  have Jb : |J| ≤ (K1 + 1) * (δ + Δ) := by
    have e : J = (J - (H / 2 + H ^ 2 / 2) * m) + (H / 2 + H ^ 2 / 2) * m := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : e' * δ ≤ δ := mul_le_of_le_one_left p1 e1
    nlinarith
  have GH : |G - H| ≤ 2 * (|R| + |J|) := by
    have h1 : |S| ≤ |R| + |J| := by rw [eS]; exact abs_sub _ _
    have h2 : |G - H| ≤ |S| + |S - (G - H)| := by
      have e : G - H = S - (S - (G - H)) := by ring
      calc |G - H| = |S - (S - (G - H))| := by rw [← e]
        _ ≤ _ := abs_sub _ _
    have h3 : K0 * h * |G - H| ≤ 1 / 2 * |G - H| := by gcongr
    linarith
  have key : (G - H) - (R - q * (1 + q) / 2 * m) = -(S - (G - H)) - (J - (H / 2 + H ^ 2 / 2) * m)
      - (H - q) * ((1 + H + q) / 2 * m) := by rw [eS]; ring
  have hq2 : |(H - q) * ((1 + H + q) / 2 * m)| ≤ E * e' * (2 * δ) := by
    rw [abs_mul]
    have : |(1 + H + q) / 2 * m| ≤ 2 * δ := by
      rw [abs_mul, abs_of_nonneg (by linarith [hH.1, hq.1])]
      gcongr; linarith [hH.2, hq.2]
    gcongr
  rw [key]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add le_rfl k)) hq2).trans ?_)
  rw [abs_neg]
  have t1 : |S - (G - H)| ≤ K0 * e' * (2 * (|R| + (K1 + 1) * (δ + Δ))) := by
    refine sl.trans ?_
    gcongr
    exact GH.trans (by gcongr)
  set X := e' * (δ + |R|) + Δ with hX
  have x0 : 0 ≤ e' * δ := by positivity
  have x1 : 0 ≤ e' * |R| := by positivity
  have x2 : e' * (Δ) ≤ Δ := mul_le_of_le_one_left E1 e1
  have eX : X = e' * δ + e' * |R| + Δ := by rw [hX]; ring
  have X0 : 0 ≤ X := by rw [eX]; linarith
  have K00 : 0 ≤ K0 := by linarith
  have K10 : 0 ≤ K1 := by linarith
  have C0 : 0 ≤ E := by linarith
  have s1 : K1 * (e' * δ + Δ) ≤ K1 * X := by gcongr; linarith
  have s2 : E * e' * (2 * δ) ≤ 2 * E * X := by
    have : E * e' * (2 * δ) = 2 * E * (e' * δ) := by ring
    rw [this]; gcongr; linarith
  have s3 : K0 * e' * (2 * (|R| + (K1 + 1) * (δ + Δ))) ≤ 2 * K0 * (K1 + 2) * X := by
    have e : K0 * e' * (2 * (|R| + (K1 + 1) * (δ + Δ)))
        = 2 * K0 * (e' * |R| + (K1 + 1) * (e' * δ + e' * (Δ))) := by ring
    have e2 : 2 * K0 * (K1 + 2) * X = 2 * K0 * (X + (K1 + 1) * X) := by ring
    rw [e, e2]; gcongr <;> linarith
  calc _ ≤ K1 * X + 2 * E * X + 2 * K0 * (K1 + 2) * X := by linarith
    _ = (K1 + 2 * E + 2 * K0 * (K1 + 2)) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right F3 X0

/-- **Comparison of two solutions** -/
theorem sol_diff (C E : ℝ) (hC : 1 ≤ C) (hE : 1 ≤ E) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : Tw C) (q H G : ℝ), K * c.e ≤ 1 → q ∈ Set.Icc (0:ℝ) 1 →
    H ∈ Set.Icc (0:ℝ) 1 → G ∈ Set.Icc (0:ℝ) 1 → |H - q| ≤ E * c.e →
    |(G - H) - ((KK c.t c.V c.z G - KK c.t c.W c.z H) - q * (1 + q) / 2 * (c.Ψ c.z - c.Φ c.z))|
      ≤ K * (c.e * (c.δ₁ + |KK c.t c.V c.z G - KK c.t c.W c.z H|) + c.δ₂ / c.h) := by
  obtain ⟨K0, hK0, H0⟩ := Cf.kap_crude C hC
  obtain ⟨K1, hK1, H1⟩ := KK_diff C hC
  obtain ⟨K, F1, F2, F3⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * K0 ≤ K ∧ K1 + 2 * E + 2 * K0 * (K1 + 2) ≤ K := by
    refine ⟨1 + 2 * K0 + (K1 + 2 * E + 2 * K0 * (K1 + 2)), ?_, ?_, ?_⟩ <;>
      have : 0 < K0 * (K1 + 2) := (by positivity) <;> linarith
  refine ⟨K, F1, fun c q H G hKe hq hH hG hHq => ?_⟩
  have a1 := c.e0; have a2 := c.h0; have a4 := c.he
  have p1 : 0 ≤ c.δ₁ := (abs_nonneg _).trans (c.d1 _ c.hz)
  have p2 : 0 ≤ c.δ₂ := (abs_nonneg _).trans (c.d2 _ c.hz)
  have E1 : 0 ≤ c.δ₂ / c.h := by positivity
  have k := H1 c H hH
  have mb := c.d1 _ c.hz
  -- slope
  have hs : K0 * c.h ≤ 1 / 2 := by
    have h1 : K0 * c.h ≤ K0 * c.e := mul_le_mul_of_nonneg_left a4 (by linarith)
    have h2 : 2 * K0 * c.e ≤ K * c.e := mul_le_mul_of_nonneg_right F2 a1.le
    linarith
  have sl : |(KK c.t c.V c.z G - KK c.t c.V c.z H) - (G - H)| ≤ K0 * c.h * |G - H| := by
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => KK c.t c.V c.z u - u)
      (f' := fun u => kap c.t c.V c.Ψ c.z u - 1) (C := K0 * c.h)
      (fun u hu => ((c.snd.dKx hu).fun_sub (hasDerivAt_id u)).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact (H0 c.snd u hu).1) hH hG
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc _ = |KK c.t c.V c.z G - G - (KK c.t c.V c.z H - H)| := by congr 1; ring
      _ ≤ _ := this
  exact sol_alg hK0 hK1 hE F3 a1 a2 a4 c.e1 p1 E1 hs hq hH hHq mb k sl (by ring)

end Tw
end Corner
