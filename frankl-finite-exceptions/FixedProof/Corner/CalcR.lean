module

public import FixedProof.Corner.CalcP

@[expose] public section

/-! `pf = F' / W` and its first two derivatives. -/
open Finset
namespace Corner

/-- `F' / W` -/
noncomputable def pf (t : ℕ) (W Φ : ℝ → ℝ) (z : ℝ) : ℝ := ∑ l ∈ range (t + 1), om W z l * Φ (z - l)

theorem moments (C : ℝ) (hC : 1 ≤ C) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → ∀ z ∈ Set.Ioo (A + t + 1) B, ∀ (X : ℕ → ℝ) (a0 a1 a2 : ℝ), 0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 →
    (∀ l ≤ t, |X l| ≤ a0 + a1 * l + a2 * (l : ℝ) ^ 2) →
    |∑ l ∈ range (t + 1), om W z l * X l| ≤ M * (a0 / h + a1 / h ^ 2 + a2 / h ^ 3) := by
  obtain ⟨M0, h0, H0⟩ := geo_moment 0
  obtain ⟨M1, h1, H1⟩ := geo_moment 1
  obtain ⟨M2, h2, H2⟩ := geo_moment 2
  have hC0 : 0 < C := by linarith
  refine ⟨1 + M0 * C ^ 1 + M1 * C ^ 2 + M2 * C ^ 3, by
    have : 0 ≤ M0 * C ^ 1 + M1 * C ^ 2 + M2 * C ^ 3 := by positivity
    linarith, fun h w t A B W Φ Φ1 Φ2 Φ3 S z hz X a0 a1 a2 p0 p1 p2 hX => ?_⟩
  have hh := S.h0
  have b0 := S.moment hz 0 H0
  have b1 := S.moment hz 1 H1
  have b2 := S.moment hz 2 H2
  have q0 : 0 < M0 * C ^ 1 := by positivity
  have q1 : 0 < M1 * C ^ 2 := by positivity
  have q2 : 0 < M2 * C ^ 3 := by positivity
  simp only [zero_add] at b0
  norm_num at b1 b2
  generalize M0 * C ^ 1 = m0 at *
  generalize M1 * C ^ 2 = m1 at *
  generalize M2 * C ^ 3 = m2 at *
  calc |∑ l ∈ range (t + 1), om W z l * X l|
      ≤ ∑ l ∈ range (t + 1), om W z l * (a0 + a1 * l + a2 * (l : ℝ) ^ 2) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
        have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
        have := S.om_pos hz (by omega : l ≤ t + 1)
        rw [abs_mul, abs_of_pos this]
        exact mul_le_mul_of_nonneg_left (hX l hl') this.le
    _ = a0 * (∑ l ∈ range (t + 1), om W z l * (l : ℝ) ^ 0) + a1 * (∑ l ∈ range (t + 1), om W z l * (l : ℝ))
        + a2 * (∑ l ∈ range (t + 1), om W z l * (l : ℝ) ^ 2) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun l _ => by ring
    _ ≤ a0 * (m0 / h ^ 1) + a1 * (m1 / h ^ 2) + a2 * (m2 / h ^ 3) := by gcongr
    _ = m0 * (a0 / h) + m1 * (a1 / h ^ 2) + m2 * (a2 / h ^ 3) := by rw [pow_one]; ring
    _ ≤ _ := by
      have x0 : 0 ≤ a0 / h := by positivity
      have x1 : 0 ≤ a1 / h ^ 2 := by positivity
      have x2 : 0 ≤ a2 / h ^ 3 := by positivity
      nlinarith [mul_nonneg q0.le x1, mul_nonneg q0.le x2, mul_nonneg q1.le x0, mul_nonneg q1.le x2,
        mul_nonneg q2.le x0, mul_nonneg q2.le x1]

section
variable (t : ℕ) (W Φ Φ1 Φ2 : ℝ → ℝ)
noncomputable def P1 (y : ℝ) : ℝ := Φ1 y / 2 + Φ y * Φ1 y / 6
noncomputable def P2 (y : ℝ) : ℝ := Φ2 y / 2 + Φ1 y ^ 2 / 6 + Φ y * Φ2 y / 6
noncomputable def dl (z : ℝ) (l : ℕ) : ℝ := Φ (z - l) - Φ z
noncomputable def pf1 (z : ℝ) : ℝ := P1 Φ Φ1 z
  - ∑ l ∈ range (t + 1), om W z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))
  - om W z (t + 1) * (dl Φ z (t + 1) * P0 Φ (z - (t + 1 : ℕ)) + P1 Φ Φ1 (z - (t + 1 : ℕ)))
noncomputable def pf2 (z : ℝ) : ℝ := P2 Φ Φ1 Φ2 z
  - ∑ l ∈ range (t + 1), om W z l * (dl Φ z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))
      + (dl Φ1 z l * E0 W Φ (z - l) + dl Φ z l * E1 W Φ Φ1 (z - l) + E2 W Φ Φ1 Φ2 (z - l)))
  - om W z (t + 1) * (dl Φ z (t + 1) * (dl Φ z (t + 1) * P0 Φ (z - (t + 1 : ℕ)) + P1 Φ Φ1 (z - (t + 1 : ℕ)))
      + (dl Φ1 z (t + 1) * P0 Φ (z - (t + 1 : ℕ)) + dl Φ z (t + 1) * P1 Φ Φ1 (z - (t + 1 : ℕ)) + P2 Φ Φ1 Φ2 (z - (t + 1 : ℕ))))
end

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ}

theorem dP0 (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ} (hy : y ∈ Set.Ioo A B) :
    HasDerivAt (P0 Φ) (P1 Φ Φ1 y) y := by
  have a := S.d1 y hy
  refine (((a.div_const 2).const_add 1).fun_add ((a.fun_pow 2).div_const 12)).congr_deriv ?_
  rw [P1]; norm_num; ring

theorem dP1 (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ} (hy : y ∈ Set.Ioo A B) :
    HasDerivAt (P1 Φ Φ1) (P2 Φ Φ1 Φ2 y) y := by
  have a := S.d1 y hy
  have a1 := S.d2 y hy
  refine ((a1.div_const 2).fun_add ((a.fun_mul a1).div_const 6)).congr_deriv ?_
  rw [P2]; ring

theorem shift {f : ℝ → ℝ} {f' : ℝ} {z : ℝ} (l : ℕ) (h : HasDerivAt f f' (z - l)) : HasDerivAt (fun u => f (u - l)) f' z := by
  simpa using h.comp_sub_const z (l : ℝ)

theorem dom_ (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) {l : ℕ} (hl : l ≤ t + 1) :
    HasDerivAt (fun u => om W u l) (om W z l * dl Φ z l) z := by
  have a := shift l (S.dW _ (S.mem_l hz hl))
  have b := S.dW z (S.mem_z hz)
  have h0 := (S.pos z (S.mem_z hz)).ne'
  refine (a.fun_div b h0).congr_deriv ?_
  rw [om, dl]; field_simp

theorem ddl (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) {l : ℕ} (hl : l ≤ t + 1) :
    HasDerivAt (fun u => dl Φ u l) (dl Φ1 z l) z :=
  (shift l (S.d1 _ (S.mem_l hz hl))).fun_sub (S.d1 z (S.mem_z hz))

theorem om_Rr (z : ℝ) (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) (hz : z ∈ Set.Ioo (A + t + 1) B) {l : ℕ} (hl : l ≤ t) :
    om W (z - l) 1 = Rr W (z - l) := by
  have h1 := S.mem_l hz (by omega : l ≤ t + 1)
  have h2 := S.mem_l hz (by omega : l + 1 ≤ t + 1)
  have e : z - (l + 1 : ℕ) = z - l - 1 := by push_cast; ring
  rw [e] at h2
  rw [Rr, neg_sub, Real.exp_sub, Real.exp_log (S.pos _ h1), Real.exp_log (S.pos _ h2), om, Nat.cast_one]

theorem pf_eq (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) :
    pf t W Φ z = P0 Φ z - ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l) - om W z (t + 1) * P0 Φ (z - (t + 1 : ℕ)) := by
  have h := S.tele hz (fun l => P0 Φ (z - l))
  simp only [Nat.cast_zero, sub_zero] at h
  have : ∑ l ∈ range (t + 1), om W z l * (P0 Φ (z - l) - om W (z - l) 1 * P0 Φ (z - (l + 1 : ℕ)))
      = pf t W Φ z + ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l) := by
    rw [pf, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
    have e : z - (l + 1 : ℕ) = z - l - 1 := by push_cast; ring
    rw [om_Rr z S hz hl', e, E0, P0, P0]; ring
  linarith

theorem dpf (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) :
    HasDerivAt (pf t W Φ) (pf1 t W Φ Φ1 z) z := by
  have key : HasDerivAt (fun z => P0 Φ z - ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l)
      - om W z (t + 1) * P0 Φ (z - (t + 1 : ℕ))) (pf1 t W Φ Φ1 z) z := by
    have s1 : HasDerivAt (fun z => ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l))
        (∑ l ∈ range (t + 1), om W z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))) z := by
      refine HasDerivAt.fun_sum fun l hl => ?_
      have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
      have h2 := S.mem_l hz (by omega : l + 1 ≤ t + 1)
      have e : z - (l + 1 : ℕ) = z - l - 1 := by push_cast; ring
      rw [e] at h2
      refine ((S.dom_ hz (by omega : l ≤ t + 1)).fun_mul (shift l (S.dE0 (S.mem_l hz (by omega)) h2))).congr_deriv ?_
      ring
    refine (((S.dP0 (S.mem_z hz)).fun_sub s1).fun_sub
      ((S.dom_ hz le_rfl).fun_mul (shift (t + 1) (S.dP0 (S.mem_l hz le_rfl))))).congr_deriv ?_
    rw [pf1]; ring
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using S.pf_eq hy

theorem dpf1 (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) :
    HasDerivAt (pf1 t W Φ Φ1) (pf2 t W Φ Φ1 Φ2 z) z := by
  have s1 : HasDerivAt (fun z => ∑ l ∈ range (t + 1), om W z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l)))
      (∑ l ∈ range (t + 1), om W z l * (dl Φ z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))
      + (dl Φ1 z l * E0 W Φ (z - l) + dl Φ z l * E1 W Φ Φ1 (z - l) + E2 W Φ Φ1 Φ2 (z - l)))) z := by
    refine HasDerivAt.fun_sum fun l hl => ?_
    have hl' : l ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hl)
    have h2 := S.mem_l hz (by omega : l + 1 ≤ t + 1)
    have e : z - (l + 1 : ℕ) = z - l - 1 := by push_cast; ring
    rw [e] at h2
    have h1 := S.mem_l hz (by omega : l ≤ t + 1)
    refine ((S.dom_ hz (by omega : l ≤ t + 1)).fun_mul (((S.ddl hz (by omega)).fun_mul (shift l (S.dE0 h1 h2))).fun_add
      (shift l (S.dE1 h1 h2)))).congr_deriv ?_
    ring
  have h1 := S.mem_l hz (le_refl (t + 1))
  refine (((S.dP1 (S.mem_z hz)).fun_sub s1).fun_sub
      ((S.dom_ hz le_rfl).fun_mul (((S.ddl hz le_rfl).fun_mul (shift (t + 1) (S.dP0 h1))).fun_add
        (shift (t + 1) (S.dP1 h1))))).congr_deriv ?_
  rw [pf2]; ring

end Sys
end Corner
