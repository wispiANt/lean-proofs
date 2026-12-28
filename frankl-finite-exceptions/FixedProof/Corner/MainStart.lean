module

public import FixedProof.Corner.MainTree
public import FixedProof.Corner.MainCutB

@[expose] public section

/-! Lemma 15: the start of the descent at a maximum. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

theorem rw_le : 1000 * (r:ℝ) ≤ P.w := by
  have h1 := E.rh
  have h2 := E.N.hw
  have h3 : 0 < P.w * P.h := mul_pos E.N.w0 E.N.h0
  have h4 := mul_le_mul_of_nonneg_right E.N.d1 h3.le
  have h5 : 1 ≤ P.w * P.h := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 P.r0.le
  have h7 : r * (P.w * P.h) = (r * P.h) * P.w := by ring
  have h8 := mul_le_mul_of_nonneg_right h1 E.N.w0.le
  linarith

theorem chi_small : 2 * r * P.chi ≤ P.h ^ 2 / P.w := by
  have h1 := E.N.chi_w 2 (by norm_num)
  have h2 := E.rw_le
  have w0 := E.N.w0
  have h3 := E.N.inv_w
  have h4 : 1 / P.w ≤ P.h ^ 2 := h3.trans (mul_le_of_le_one_left (by positivity) (by linarith [E.N.d1]))
  have h5 : 2 * r / P.w ≤ 1 := by rw [div_le_one w0]; linarith [P.r0]
  calc 2 * r * P.chi ≤ 2 * r * (1 / P.w * (P.w ^ 2)⁻¹) := by have := P.r0; gcongr
    _ = 1 / P.w * (2 * r / P.w) * (1 / P.w) := by field_simp
    _ ≤ P.h ^ 2 * 1 * (1 / P.w) := by gcongr
    _ = _ := by ring

theorem Rk_x (m : ℕ) : P.Rk m (P.x m) := by
  unfold Dat.Rk; rw [sub_self, abs_zero]; have := E.N.et0; have := P.t0; positivity

theorem win_t {m : ℕ} {D : ℝ} (hw : P.Win m D) : P.t ≤ m := by
  have h1 := E.tx hw (E.Rk_x m)
  have h2 : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le
  have h3 : 0 < P.x m := by linarith [P.t0]
  unfold Dat.x at h3
  have h4 := (div_pos_iff_of_pos_right P.r0).mp h3
  have : (P.t:ℝ) ≤ m := by linarith
  exact_mod_cast this

/-- the lower bound for the product, in terms of the envelope -/
theorem prod_low (hM1 : (2 * C + r + 2) * δ ≤ 1 / 2) {D : Fin r → Finset (Finset ℕ)} (hO : ∏ i, (D i).card = Om r P.n P.t P.d)
    {N : Fin r → ℝ} (hN : ∀ i, (1 - P.chi) * (D i).card ≤ N i) (hD : ∀ i, 0 < (D i).card) :
    r * Real.log (P.F P.Jd P.d (P.x P.Jd)) - (18 * r * r * (r + 1) * C + 1) * (P.h ^ 2 / P.w) ≤ ∑ i, Real.log (N i) := by
  have WJ : P.Win P.Jd P.d := by simpa using (E.env_low hM1 (a := 0) (by omega) (by omega)).1
  have htJ := E.win_t WJ
  have hr0' : 0 < r := by have := P.r3; omega
  obtain ⟨a, ha⟩ : ∃ a, a = (P.Jd - P.t) % r := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (P.Jd - P.t) / r := ⟨_, rfl⟩
  have har : a < r := ha ▸ Nat.mod_lt _ hr0'
  have hdiv := Nat.div_add_mod (P.Jd - P.t) r
  rw [← ha, ← hK] at hdiv
  have hms : P.Jd - a = P.t + r * K := by omega
  obtain ⟨W, -, h1⟩ := E.env_low hM1 har.le (by omega)
  rw [hms] at W h1
  have hx : P.x (P.t + r * K) = K := by
    unfold Dat.x; push_cast; have := P.r0; field_simp; ring
  rw [hx] at h1
  have hRk := E.Rk_x (P.t + r * K)
  rw [hx] at hRk
  have h2 := E.F_ball W hRk
  have F0 := E.Fpos W hRk
  have FJ := E.Fpos WJ (E.Rk_x _)
  have h3 : (((ball P.n P.d (P.t + r * K) K).card ^ r : ℕ) : ℝ) ≤ ∏ i, ((D i).card : ℝ) := by
    have h4 := (ball_rows (r := r) (d := P.d) (t := P.t) (E.win_le W) (K := fun _ => K) (by simp; omega)).le'
    rw [prod_const, card_univ, Fintype.card_fin] at h4
    rw [← Nat.cast_prod, hO]
    exact_mod_cast h4
  have hc := E.N.chi1
  have hc0 := E.N.chi0
  have hDr : ∀ i, (0:ℝ) < (D i).card := fun i => Nat.cast_pos.mpr (hD i)
  have h5 : r * Real.log (P.F (P.t + r * K) P.d K) ≤ ∑ i, Real.log ((D i).card : ℝ) := by
    rw [← Real.log_prod (fun i _ => (hDr i).ne'), ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ h3)
    push_cast
    exact pow_le_pow_left₀ F0.le h2 r
  have h6 : ∀ i, Real.log ((D i).card : ℝ) ≤ Real.log (N i) + 2 * P.chi := fun i => by
    have h7 : ((D i).card : ℝ) ≤ N i * Real.exp (2 * P.chi) := by
      have h8 := Real.add_one_le_exp (2 * P.chi)
      have h9 : (0:ℝ) ≤ N i := le_trans (mul_nonneg (by linarith) (hDr i).le) (hN i)
      have h10 : 1 ≤ (1 - P.chi) * (2 * P.chi + 1) := by nlinarith
      calc ((D i).card : ℝ) ≤ ((1 - P.chi) * (2 * P.chi + 1)) * (D i).card := le_mul_of_one_le_left (hDr i).le h10
        _ = ((1 - P.chi) * (D i).card) * (2 * P.chi + 1) := by ring
        _ ≤ N i * Real.exp (2 * P.chi) := by gcongr; exact hN i
    have h9 : (0:ℝ) < N i := lt_of_lt_of_le (mul_pos (by linarith) (hDr i)) (hN i)
    have := Real.log_le_log (hDr i) h7
    rwa [Real.log_mul h9.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have h7 := sum_le_sum fun i (_ : i ∈ univ) => h6 i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  have h8 := Real.log_le_log FJ h1
  rw [Real.log_mul F0.ne' (Real.exp_pos _).ne', Real.log_exp] at h8
  have h9 := mul_le_mul_of_nonneg_left h8 P.r0.le
  have h10 := E.chi_small
  have hC := E.C0
  have e0 : 0 ≤ P.h ^ 2 / P.w := by have := E.N.w0; positivity
  have h11 : r * (a * (18 * (r + 1) * C * (P.h ^ 2 / P.w))) ≤ r * (r * (18 * (r + 1) * C * (P.h ^ 2 / P.w))) := by
    have : (a:ℝ) ≤ r := by exact_mod_cast har.le
    gcongr
  linarith

/-- **Lemma 15**, the analytic part. `C₁` is the constant of `prod_low`. -/
theorem start_an {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hwC : C₁ ≤ P.w) {m : ℕ} (hw : P.Win m P.d) {B U Y : ℝ} (hB : P.Rk m B) (hU : P.Rk m U)
    (hY : P.Rk m Y) (hBU : B ≤ U) (hYB : Y = B - (4 * r * (U - B) + 1)) {N : Fin r → ℝ} (hN0 : ∀ i, 0 < N i)
    (hNU : ∀ i, N i ≤ P.F m P.d U) (hlow : r * Real.log (P.F m P.d B) - C₁ * (P.h ^ 2 / P.w) ≤ ∑ i, Real.log (N i)) :
    (∀ i, Y ≤ P.rad m P.d (N i) ∧ P.rad m P.d (N i) ≤ U) ∧
    -(C₁ * P.h / P.w) ≤ ∑ i, P.rad m P.d (N i) - r * B ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ P.h / P.w → ∑ i, P.rad m P.d (N i) - r * B ≤ q → ∀ i, |P.rad m P.d (N i) - B| ≤ 2 * C * (C₁ + 18 * r) * P.h := by
  have hh := E.N.h0
  have w0 := E.N.w0
  have hr0 := P.r0
  have hr3 := P.r3'
  have hC := E.C0
  have L0 := E.N.L0
  have L1 := E.N.L_ge
  have L2 := E.N.L_le
  have hce := E.Ce'
  have hce0 : 0 ≤ C * P.et := mul_nonneg hC.le E.N.et0.le
  obtain ⟨e, he⟩ : ∃ e, e = C₁ * (P.h ^ 2 / P.w) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  have e1 : e ≤ P.h := by
    have h1 : e = (C₁ / P.w) * P.h * P.h := by rw [he]; ring
    have h2 : C₁ / P.w ≤ 1 := (div_le_one w0).mpr hwC
    have h3 : P.h ≤ 1 := by linarith [E.N.hle, E.N.d1]
    rw [h1]
    calc _ ≤ 1 * P.h * 1 := by gcongr
      _ = _ := by ring
  rw [← he] at hlow
  have FU := E.Fpos hw hU
  have FB := E.Fpos hw hB
  have FY := E.Fpos hw hY
  have gU := (E.log_growth hw hB hU hBU).2
  have hYB' : Y ≤ B := by rw [hYB]; have : 0 ≤ 4 * r * (U - B) := by have := sub_nonneg.mpr hBU; positivity
                          linarith
  have gY := (E.log_growth hw hY hB hYB').1
  have k1 : (1 + 3 * (C * P.et)) * P.L * (U - B) ≤ 1.1 * P.L * (U - B) := by
    have := sub_nonneg.mpr hBU; gcongr; linarith
  have k2 : 0.9 * P.L * (B - Y) ≤ (1 - 3 * (C * P.et)) * P.L * (B - Y) := by
    have := sub_nonneg.mpr hYB'; gcongr; linarith
  have key : ∀ i, P.F m P.d Y ≤ N i := fun i => by
    have h1 : ∑ l ∈ univ.erase i, Real.log (N l) ≤ (r - 1) * Real.log (P.F m P.d U) := by
      refine (sum_le_sum fun l _ => Real.log_le_log (hN0 l) (hNU l)).trans (le_of_eq ?_)
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by have := P.r3; omega), Nat.cast_one]
    have h2 := add_sum_erase univ (fun l => Real.log (N l)) (mem_univ i)
    rw [← h2] at hlow
    refine (Real.log_le_log_iff FY (hN0 i)).mp ?_
    have h3 : (r - 1 : ℝ) * Real.log (P.F m P.d U) ≤ (r - 1) * (Real.log (P.F m P.d B) + 1.1 * P.L * (U - B)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ P.L * (U - B) := mul_nonneg L0.le (sub_nonneg.mpr hBU)
    have h5 : 0 ≤ r * (P.L * (U - B)) := by positivity
    have h6 : P.L * (B - Y) = 4 * (r * (P.L * (U - B))) + P.L := by rw [hYB]; ring
    linarith
  have hrad : ∀ i, Y ≤ P.rad m P.d (N i) ∧ P.rad m P.d (N i) ≤ U ∧ P.F m P.d (P.rad m P.d (N i)) = N i := fun i =>
    E.rad_between hw hY hU (key i) (hNU i)
  have hRk : ∀ i, P.Rk m (P.rad m P.d (N i)) := fun i => by
    obtain ⟨h1, h2, -⟩ := hrad i
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hY).1], by linarith [(abs_le.mp hU).2]⟩
  obtain ⟨φ, hφ, hφL⟩ := E.dlog hw hB
  have hφ1 : 0.9 * P.L ≤ φ ∧ φ ≤ 1.1 * P.L := by
    obtain ⟨h1, h2⟩ := abs_le.mp hφL
    have : 3 * (C * P.et) * P.L ≤ 0.1 * P.L := by gcongr; linarith
    constructor <;> linarith
  have hI : ∀ {z}, P.Rk m z ↔ z ∈ Set.Icc (P.x m - 2 * P.et * P.t) (P.x m + 2 * P.et * P.t) := fun {z} => by
    unfold Dat.Rk; rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have tan : ∀ i, Real.log (N i) ≤ Real.log (P.F m P.d B) + φ * (P.rad m P.d (N i) - B) -
      1 / (2 * (C * P.w)) * (P.rad m P.d (N i) - B) ^ 2 := fun i => by
    have h1 := tangent (f := fun y => Real.log (P.F m P.d y)) (c := 1 / (2 * (C * P.w))) (y := P.rad m P.d (N i)) (B := B)
      (fun z hz => (E.dlog hw (hI.mpr hz)).choose_spec.1.differentiableAt) (fun z hz => (E.K.conc hw (hI.mpr hz)).1)
      (fun z hz => by
        have h1 := (E.K.conc hw (hI.mpr hz)).2
        have h2 : 2 * (1 / (2 * (C * P.w))) = 1 / (C * P.w) := by field_simp
        rw [h2]; linarith) (hI.mp hB) (hI.mp (hRk i))
    rw [hφ.deriv] at h1
    rwa [(hrad i).2.2] at h1
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => tan i
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  obtain ⟨SS, hSS⟩ : ∃ SS, SS = ∑ i, P.rad m P.d (N i) - r * B := ⟨_, rfl⟩
  rw [← hSS] at hsum ⊢
  have sq0 : 0 ≤ 1 / (2 * (C * P.w)) * ∑ i, (P.rad m P.d (N i) - B) ^ 2 := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨fun i => ⟨(hrad i).1, (hrad i).2.1⟩, ?_, fun q q0 hq hSq i => ?_⟩
  · have h1 : -e ≤ φ * SS := by linarith
    by_contra hcon; push Not at hcon
    have h2 : 0 ≤ C₁ * P.h / P.w := by positivity
    have h3 : φ * SS < φ * -(C₁ * P.h / P.w) := mul_lt_mul_of_pos_left hcon (by linarith)
    have h4 : P.h * (C₁ * P.h / P.w) ≤ φ * (C₁ * P.h / P.w) := mul_le_mul_of_nonneg_right (by linarith) h2
    have h5 : P.h * (C₁ * P.h / P.w) = e := by rw [he]; ring
    linarith
  · have h1 : φ * SS ≤ 18 * r * (P.h ^ 2 / P.w) := by
      calc φ * SS ≤ φ * q := mul_le_mul_of_nonneg_left hSq (by linarith)
        _ ≤ (18 * r * P.h) * (P.h / P.w) := by gcongr; linarith [mul_pos hr0 hh]
        _ = _ := by ring
    have h2 := single_le_sum (f := fun l => (P.rad m P.d (N l) - B) ^ 2) (fun l _ => sq_nonneg _) (mem_univ i)
    have h3 : 1 / (2 * (C * P.w)) * (P.rad m P.d (N i) - B) ^ 2 ≤ (C₁ + 18 * r) * (P.h ^ 2 / P.w) := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * (C * P.w)) by positivity)
      linarith
    obtain ⟨y, hy⟩ : ∃ y, y = P.rad m P.d (N i) - B := ⟨_, rfl⟩
    rw [← hy] at h3 ⊢
    have h4 : y ^ 2 ≤ 2 * C * (C₁ + 18 * r) * P.h ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (C * P.w) by positivity)
      have e2 : 2 * (C * P.w) * (1 / (2 * (C * P.w)) * y ^ 2) = y ^ 2 := by field_simp
      have e3 : 2 * (C * P.w) * ((C₁ + 18 * r) * (P.h ^ 2 / P.w)) = 2 * C * (C₁ + 18 * r) * P.h ^ 2 := by field_simp
      rwa [e2, e3] at h5
    refine abs_le_of_sq_le_sq (h4.trans ?_) (by positivity)
    have h6 : 1 ≤ 2 * C * (C₁ + 18 * r) := by
      calc (1:ℝ) = 1 * 1 := (one_mul _).symm
        _ ≤ 2 * C * (C₁ + 18 * r) := by gcongr; linarith [E.K.C1]; linarith
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * C * (C₁ + 18 * r) by positivity)) (sq_nonneg P.h)
    calc _ = 2 * C * (C₁ + 18 * r) * 1 * P.h ^ 2 := by ring
      _ ≤ _ := h7
      _ = _ := by ring

end Env
end Corner
