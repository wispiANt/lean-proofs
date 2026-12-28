module

public import FixedProof.Corner.DescAFacts
public import FixedProof.Corner.DescAVec

@[expose] public section

set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- the last computation of Lemma 12, numbers only. `Y = ∑ (z_i + H_i)`, `Bm`, `Bs`, `Bs'` envelope values, `b` the bound of the slope -/
theorem step_num {R sX sX' Y Bm Bs Bs' p E E₀ g G Hb sl h κ b χ C K : ℝ} (R3 : 3 ≤ R) (h0 : 0 ≤ h) (h1 : h ≤ 1) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 2)
    (p0 : 0 ≤ p) (p2 : p ≤ 2) (hE : E = 1 - p) (χ0 : 0 ≤ χ) (C1 : 1 ≤ C) (e0 : 0 ≤ E₀) (e1 : E₀ ≤ 1) (e2 : E ≤ E₀) (e3 : E₀ ≤ E + C * χ)
    (g0 : 0 ≤ g) (G0 : 0 ≤ G) (G1 : G ≤ 1) (hB : R * (Bm - Bs) = 1 + G) (hB' : R * |Bs' - Bs| ≤ 1 / 2 * (p * G))
    (row : sX - p - R * E * Hb + κ / 40 * h * R * p * E - K ≤ sX')
    (hH1 : |1 - R * Hb| ≤ 1) (hH : R * Hb ≤ 1 - g + G + sl * (Y - (R * Bm - g)) + R * χ) (hY : |Y - sX| ≤ R * p + R * C * χ)
    (hsl : |sl| ≤ b) (hb : b ≤ κ * h / 80) (hb0 : 0 ≤ b) :
    (1 - E₀ * sl) * (sX - R * Bm) + κ / 80 * (h * p * E₀ + E₀ * g + p * G) - (K + 5 * R * C * χ) ≤ sX' - R * Bs' := by
  have Cχ : 0 ≤ C * χ := by positivity
  have R0 : 0 ≤ R := by linarith
  have χC : χ ≤ C * χ := le_mul_of_one_le_left χ0 C1
  have κh : κ * h ≤ 1 / 2 := by have := mul_le_mul κ1 h1 h0 (by norm_num); linarith
  have a1 : R * Bs' ≤ R * Bs + 1 / 2 * (p * G) := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (Bs' - Bs)) R0; linarith
  -- replace `E` by `E₀`
  have a2 : E₀ * (1 - R * Hb) - C * χ ≤ E * (1 - R * Hb) := by
    have : (E₀ - E) * (1 - R * Hb) ≤ C * χ * 1 :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ E₀ - E)]
        exact mul_le_mul (by linarith) hH1 (abs_nonneg _) Cχ)
    linarith
  have a3 := mul_le_mul_of_nonneg_left hH e0
  have a4 : E₀ * (sl * (Y - sX)) ≤ E₀ * (b * (R * p)) + R * C * χ := by
    have c1 : sl * (Y - sX) ≤ b * (R * p + R * C * χ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul hsl hY (abs_nonneg _) hb0
    have c2 := mul_le_mul_of_nonneg_left c1 e0
    have c3 : E₀ * b * (R * C * χ) ≤ 1 * (R * C * χ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc E₀ * b ≤ 1 * 1 := mul_le_mul e1 (by linarith) hb0 zero_le_one
        _ = 1 := one_mul 1
    linarith
  have a5 : E₀ * (sl * g) ≤ 1 / 2 * (E₀ * g) := by
    have : sl * g ≤ 1 / 2 * g := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hsl.trans (by linarith))) g0
    have := mul_le_mul_of_nonneg_left this e0
    linarith
  have a6 : E₀ * G ≤ (1 - p) * G + C * χ := by
    have c1 : E₀ * G ≤ (E + C * χ) * G := mul_le_mul_of_nonneg_right e3 G0
    have c2 : C * χ * G ≤ C * χ * 1 := mul_le_mul_of_nonneg_left G1 Cχ
    rw [hE] at c1; linarith
  have a7 : κ / 40 * h * R * p * E₀ - R * C * χ ≤ κ / 40 * h * R * p * E := by
    have c1 : κ / 40 * h * R * p * E₀ ≤ κ / 40 * h * R * p * (E + C * χ) := mul_le_mul_of_nonneg_left e3 (by positivity)
    have c2 : κ / 40 * h * p ≤ 1 := by
      have : κ * h * p ≤ 1 / 2 * 2 := mul_le_mul κh p2 p0 (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right c2 (show 0 ≤ R * (C * χ) by positivity)
    linarith
  have a8 : E₀ * (b * (R * p)) ≤ κ / 80 * h * R * p * E₀ := by
    have := mul_le_mul_of_nonneg_right hb (show 0 ≤ R * p * E₀ by positivity)
    linarith
  have a9 : κ / 80 * (h * p * E₀) ≤ κ / 80 * h * R * p * E₀ := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ R by linarith) (show 0 ≤ κ / 80 * (h * p * E₀) by positivity)
    linarith
  have b1 : κ / 80 * (E₀ * g) ≤ 1 / 2 * (E₀ * g) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b2 : κ / 80 * (p * G) ≤ 1 / 2 * (p * G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b3 : E₀ * (R * χ) ≤ 1 * (R * (C * χ)) := mul_le_mul e1 (mul_le_mul_of_nonneg_left χC R0) (by positivity) zero_le_one
  have b4 : C * χ ≤ R * C * χ := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ R by linarith) Cχ; linarith
  have b5 : R * E * Hb = E - E * (1 - R * Hb) := by ring
  rw [b5] at row
  linarith

namespace Env
variable {δ C B κ : ℝ} {P : Dat r} (E : Env δ C P) (S : Sh B P) {x : Nd r} (hx : P.Ok x)
include E hx

/-- the envelope one width below a node: `B_s` is a radius, `r (B_m - B_s) = 1 + G`, `r H(B_s) = 1 - g₊ + G` -/
theorem env_at (hD : x.D ≤ P.d + P.ep * P.t) : P.Rk (x.m - 1) (P.B (x.m - 1) x.D) ∧ 0 ≤ P.G (x.m - 1) x.D ∧ P.G (x.m - 1) x.D ≤ 1 ∧
    r * (P.B x.m x.D - P.B (x.m - 1) x.D) = 1 + P.G (x.m - 1) x.D ∧
    r * P.H (x.m - 1) x.D (P.B (x.m - 1) x.D) = 1 - max 0 (P.g (x.m - 1) x.D) + P.G (x.m - 1) x.D := by
  have N := E.N
  have r0 := P.r0; have h0 := N.h0; have w0 := N.w0; have t0 := P.t0; have et0 := N.et0
  have etw := E.etw; have ett := E.ett
  obtain ⟨a1, a2⟩ := abs_le.mp hx.wm
  have ew : P.et * P.w ≤ 1 / 100 * P.w := mul_le_mul_of_nonneg_right (N.et1.trans N.d1) w0.le
  have m2 : 2 ≤ x.m := by
    have : (2:ℝ) ≤ x.m := by linarith
    exact_mod_cast this
  obtain ⟨u, hu⟩ : ∃ u, x.m = u + 1 + 1 := ⟨x.m - 2, by omega⟩
  have hs1 : x.m - 1 = u + 1 := by omega
  obtain ⟨hw, hw'⟩ := E.win_ok hx hu
  have hwu : P.Win u x.D := by
    rw [hu] at a1 a2; push_cast at a1 a2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hx.D0, hw.2.2⟩
  rw [hs1, hu]
  have hD0 := hx.D0
  generalize x.D = D at hw hw' hwu hD hD0 ⊢
  have hG0 : 0 ≤ P.G (u + 1) D := by
    obtain ⟨-, -, j3⟩ := E.K.J1 hD0 hD
    by_cases hg : 0 ≤ P.g (u + 1) D
    · unfold Dat.G; rw [ite_eq_left hg]
    · have h2 := j3 hw
      exact (h2.2.2 (by have := mt h2.1.mpr hg; omega)).1
  have X0 : ∀ m, P.Rk m (P.x m) := fun m => by
    unfold Dat.Rk; rw [sub_self, abs_zero]; positivity
  have hRB : P.Rk (u + 1) (P.B (u + 1) D) := by
    by_cases hg : 0 ≤ P.g u D
    · have : P.B (u + 1) D = P.x (u + 1) := by
        change (if 0 ≤ P.g u D then P.x (u + 1) else _) = _; rw [ite_eq_left hg]
      rw [this]; exact X0 _
    · obtain ⟨j1, -, j3⟩ := E.K.J1 hD0 hD
      have h2 := j3 hwu
      have hJ : P.J D < u + 1 := by have := mt h2.1.mpr hg; omega
      obtain ⟨-, -, b1, b2⟩ := h2.2.2 hJ
      -- the turn is inside the window
      have hJw : |((P.J D : ℕ) : ℝ) - P.w| ≤ 2 * P.et * P.w := by
        classical
        have hne : P.J D ≠ 0 := by omega
        have : P.J D = Nat.findGreatest (fun m => 1 ≤ m ∧ |(m : ℝ) - P.w| ≤ 2 * P.et * P.w ∧ 0 ≤ P.g (m - 1) D) P.n := by
          unfold Dat.J; congr
        exact (Nat.findGreatest_of_ne_zero this.symm hne).2.1
      have c1 := (abs_le.mp hJw).1
      have c2 : ((P.J D : ℕ) : ℝ) < u + 1 := by exact_mod_cast hJ
      rw [hu] at a2; push_cast at a2
      have c3 : ((u:ℝ) + 1 - P.J D) ^ 2 ≤ (3 * (P.et * P.w)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have c4 : C * P.h * ((u:ℝ) + 1 - P.J D) ^ 2 / P.w ≤ 9 * (C * P.et) * P.et * (P.w * P.h) := by
        rw [div_le_iff₀ w0]
        have := mul_le_mul_of_nonneg_left c3 (show 0 ≤ C * P.h by have := E.C0; positivity)
        linarith
      have c5 : P.w * P.h ≤ P.t := by
        have := N.t2
        have h6 : P.t / (r:ℝ) ≤ P.t / 3 := div_le_div_of_nonneg_left t0.le (by norm_num) P.r3'
        have := mul_le_mul_of_nonneg_right N.d1 (mul_pos w0 h0).le
        linarith
      have c6 : 9 * (C * P.et) * P.et * (P.w * P.h) ≤ 1 * P.et * P.t := by
        have := E.Ce'; have := E.C0
        gcongr; linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hRB, hG0, ?_⟩
  by_cases hg : 0 ≤ P.g (u + 1) D
  · have hgu : 0 ≤ P.g u D := by
      have := (E.K.g1 hwu hw).1
      have : 0 ≤ P.h / (C * P.w) := by have := E.C0; positivity
      linarith
    have e1 : P.B (u + 1) D = P.x (u + 1) := by
      change (if 0 ≤ P.g u D then P.x (u + 1) else _) = _; rw [ite_eq_left hgu]
    have e2 : P.B (u + 1 + 1) D = P.x (u + 1 + 1) := by
      change (if 0 ≤ P.g (u + 1) D then P.x (u + 1 + 1) else _) = _; rw [ite_eq_left hg]
    have e3 : P.G (u + 1) D = 0 := by unfold Dat.G; rw [ite_eq_left hg]
    rw [e1, e2, e3, max_eq_right hg, P.x_succ (u + 1)]
    refine ⟨by norm_num, by field_simp; ring, ?_⟩
    unfold Dat.g; ring
  · have e2 : P.B (u + 1 + 1) D = P.B (u + 1) D + P.H (u + 1) D (P.B (u + 1) D) := by
      change (if 0 ≤ P.g (u + 1) D then P.x (u + 1 + 1) else _) = _; rw [ite_eq_right hg]
    have e3 : P.G (u + 1) D = r * P.H (u + 1) D (P.B (u + 1) D) - 1 := by
      unfold Dat.G; rw [ite_eq_right hg, e2]; ring
    have e4 := (abs_le.mp ((E.K.H1 hw hRB).trans (mul_le_mul_of_nonneg_right E.Ce' h0.le))).2
    have e5 := mul_le_mul_of_nonneg_left e4 r0.le
    have e6 : (r:ℝ) * (1 / r) = 1 := by field_simp
    have := E.rh
    rw [e2, max_eq_left (not_le.mp hg).le]
    refine ⟨by rw [e3]; linarith, by rw [e3]; ring, by rw [e3]; ring⟩

include S in
/-- parts 1 and 3 of Lemma 12: the rows, without the envelope -/
theorem step_rows (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 2) (ha : 3200 * r * era B C δ ≤ κ) :
    ∑ l, P.XX x l - P.pp x - r * (1 - P.pp x) * ((∑ l, P.H (x.m - 1) x.D (P.zz x l)) / r)
      + κ / 40 * P.h * r * P.pp x * (1 - P.pp x) - 30 * r * erz B C P ≤ ∑ i, P.pr x i * ∑ l, P.XX (P.child κ x i) l := by
  have N := E.N
  have r0 := P.r0; have r3 := P.r3'
  obtain ⟨z0, z1⟩ := E.erz_le S
  have a0 : 0 ≤ era B C δ := z0.trans z1
  have he : era B C δ ≤ 1 := by
    have : 1 * era B C δ ≤ 3200 * r * era B C δ := mul_le_mul_of_nonneg_right (by linarith) a0
    linarith
  have hp : ∑ i, P.ll x i = r * P.pp x := by rw [E.pp_eq hx]; field_simp
  have hR : ∑ _i : Fin r, (1:ℝ) = r := by simp
  have hH : ∑ i, P.H (x.m - 1) x.D (P.zz x i) = r * ((∑ l, P.H (x.m - 1) x.D (P.zz x l)) / r) := by field_simp
  have hχ : C * P.chi ≤ erz B C P ∧ P.chi ≤ erz B C P := by
    have := E.B1 S; have := E.K.C1; have := N.chi0
    unfold erz
    have : 0 ≤ B * P.chi := by positivity
    have : 1 * P.chi ≤ C * P.chi := by gcongr
    constructor <;> linarith
  have hq := P.r_inv
  have hh : P.h ≤ 1 / 100 := N.hle.trans N.d1
  have A := fun i => E.rowA S hx he i
  have G := gain (P.ll x) (P.TT x) (P.yq x) (P.pr x) hR hp rfl r3 N.h0.le (by linarith) κ0 κ1 a0 ha z0 z1
    (fun i => (E.ll_mem hx i).1) (fun i => (E.ll_mem hx i).2.trans (by linarith)) (fun i => (A i).2.1)
    (fun i => (A i).2.2.1) (fun i => by linarith [(A i).2.2.2.1]) (fun i => (A i).2.2.2.2)
    (fun i => by have := (abs_le.mp (E.pr_near hx i)).2; linarith) (fun i => E.pr_nonneg hx i)
  have R := rule_sum (P.ll x) (fun i => P.H (x.m - 1) x.D (P.zz x i)) (b := 1 / 20 * P.h) hR hp rfl hH r0.ne'
  have hE : (∑ l, (1 - P.ll x l)) / r = 1 - P.pp x := by rw [sum_sub_distrib, hR, hp]; field_simp
  have hpr : ∀ i, P.pr x i = 1 / r + (P.H (x.m - 1) x.D (P.zz x i) - (∑ l, P.H (x.m - 1) x.D (P.zz x l)) / r)
      + 1 / 20 * P.h * ((1 - P.ll x i) - (1 - P.pp x)) := fun i => by unfold Dat.pr; rw [hE]
  simp_rw [← hpr] at R
  have M : ∑ l, (P.zz x l - P.pr x l * P.ll x l + (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l) - erz B C P) ≤
      ∑ i, P.pr x i * ∑ l, P.XX (P.child κ x i) l := by
    refine (sum_le_sum fun l _ => E.mean_low S hx he κ0.le κ1 l).trans (le_of_eq ?_)
    rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  refine le_trans ?_ M
  have key : ∑ l, (P.XX x l - (P.pr x l * P.ll x l + (1 - P.ll x l) * P.H (x.m - 1) x.D (P.zz x l)) +
      (P.h * (P.ll x l * (1 - P.ll x l)) - era B C δ * P.h * (P.ll x l * |1 - P.ll x l|) - P.TT x l +
        (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l)) - 2 * erz B C P * 1) ≤
      ∑ l, (P.zz x l - P.pr x l * P.ll x l + (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l) - erz B C P) :=
    sum_le_sum fun l _ => by linarith [(A l).1]
  refine le_trans ?_ key
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, R, ← mul_sum, hR]
  have : 0 ≤ r * erz B C P := by positivity
  linarith

include S in
/-- **Lemma 12** with explicit constants: `c = κ/80`, `|A - 1| ≤ B/w`, error `(1000 r (B + C)) χ` -/
theorem step (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 2) (ha : 3200 * r * era B C δ ≤ κ) (hD : x.D ≤ P.d + P.ep * P.t)
    (hBR : r * |P.B (x.m - 1) (x.D + κ * P.h * P.pp x) - P.B (x.m - 1) x.D| ≤ 1 / 2 * (P.pp x * P.G (x.m - 1) x.D)) :
    ∃ A : ℝ, |A - 1| ≤ B / P.w ∧ A * P.SS x + κ / 80 * P.gam x - 1000 * r * (B + C) * P.chi ≤
      ∑ i, P.pr x i * P.SS (P.child κ x i) := by
  have N := E.N
  have r0 := P.r0; have r3 := P.r3'; have h0 := N.h0; have w0 := N.w0; have χ0 := N.chi0; have d0 := N.d0
  have C1 := E.K.C1; have B1 := E.B1 S
  have hh : P.h ≤ 1 / 100 := N.hle.trans N.d1
  obtain ⟨hRB, G0, G1, hBm, hHB⟩ := E.env_at hx hD
  obtain ⟨p0, p1⟩ := E.pp_mem hx
  have p2 := E.pp2 hx
  have cc := E.Cchi'
  have hw := E.win_pred hx
  have hw' : P.Win (x.m - 1 + 1) x.D := by
    have := E.win_self hx; rwa [Nat.sub_add_cancel hx.m1]
  obtain ⟨b₅, b5, b5', ht⟩ := S.tan
  obtain ⟨sl, s1, s2⟩ := ht _ _ hw hw' _ hRB
  have rows := E.step_rows S hx κ0 κ1 ha
  have hp : P.pp x = (∑ i, P.ll x i) / r := E.pp_eq hx
  have hE0 : P.E0 x = max 0 (1 - P.pp x) := by rw [E.E0_eq, hp]
  have e2 : 1 - P.pp x ≤ P.E0 x := by rw [hE0]; exact le_max_right _ _
  have cχ : 0 ≤ C * P.chi := by positivity
  have e3 : P.E0 x ≤ 1 - P.pp x + C * P.chi := by rw [hE0]; exact max_le (by linarith) (by linarith)
  have e1 : P.E0 x ≤ 1 := by rw [hE0]; exact max_le zero_le_one (by linarith)
  have hb : B / P.w ≤ κ * P.h / 80 := by
    have c1 : B / P.w ≤ B * (δ * P.h) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left N.inv_w' (by linarith)
    have c2 : 80 * (B * δ) ≤ κ := by
      refine le_trans ?_ ha
      unfold era
      have : 0 ≤ B * δ := by positivity
      have : 0 ≤ C * δ := by have := E.C0; positivity
      have : 3 * (8 * (B + C) * δ) ≤ r * (8 * (B + C) * δ) := mul_le_mul_of_nonneg_right r3 (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right c2 h0.le
    linarith
  -- the mean of `H`
  set Hb := (∑ l, P.H (x.m - 1) x.D (P.zz x l)) / r with hHb
  have rHb : r * Hb = ∑ l, P.H (x.m - 1) x.D (P.zz x l) := by rw [hHb]; field_simp
  have cst : ∀ c : ℝ, ∑ _l : Fin r, c = r * c := fun c => by simp
  have hH1 : |1 - r * Hb| ≤ 1 := by
    have c1 : ∀ l, |P.H (x.m - 1) x.D (P.zz x l) - 1 / r| ≤ 1 / 3000 * P.h := fun l =>
      (E.K.H1 hw (E.rk_z hx l)).trans (mul_le_mul_of_nonneg_right E.Ce' h0.le)
    have c2 : r * Hb - 1 = ∑ l, (P.H (x.m - 1) x.D (P.zz x l) - 1 / r) := by
      rw [sum_sub_distrib, cst, rHb]; field_simp
    rw [abs_sub_comm, c2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => c1 l).trans ?_)
    rw [cst]; have := E.rh; linarith
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = ∑ l, (P.zz x l + P.H (x.m - 1) x.D (P.zz x l)) := ⟨_, rfl⟩
  have hH : r * Hb ≤ 1 - max 0 (P.g (x.m - 1) x.D) + P.G (x.m - 1) x.D +
      sl * (Y - (r * P.B x.m x.D - max 0 (P.g (x.m - 1) x.D))) + r * P.chi := by
    have c1 := sum_le_sum fun l (_ : l ∈ univ) => s2 _ (E.rk_z hx l)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, cst, cst, cst, ← hYd, ← rHb] at c1
    have c2 : r * (P.B (x.m - 1) x.D + P.H (x.m - 1) x.D (P.B (x.m - 1) x.D)) = r * P.B x.m x.D - max 0 (P.g (x.m - 1) x.D) := by
      linarith
    rw [c2, hHB] at c1
    exact c1
  have hY : |Y - ∑ l, P.XX x l| ≤ r * P.pp x + r * C * P.chi := by
    have c1 : ∀ l, |P.zz x l + P.H (x.m - 1) x.D (P.zz x l) - P.XX x l| ≤ P.ll x l + C * P.chi := fun l => by
      have d1 := abs_le.mp (E.X_z hx l)
      have d2 := (E.ll_mem hx l).1
      obtain ⟨d3, d4⟩ := E.Hz hx l
      have d5 : C * P.h * min (P.ll x l) |1 - P.ll x l| ≤ 1 / 2 * P.ll x l := by
        have h6 : C * P.h ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_left E.N.hle E.C0.le; linarith [E.Cd]
        exact mul_le_mul h6 (min_le_left _ _) (le_min d2 (abs_nonneg _)) (by norm_num)
      have d6 := mul_le_mul_of_nonneg_left d4 d2
      have d7 := mul_nonneg d2 d3
      exact abs_le.mpr ⟨by linarith [d1.2], by linarith [d1.1]⟩
    rw [hYd, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => c1 l).trans (le_of_eq ?_))
    rw [sum_add_distrib, cst, hp]; field_simp
  have b0 : 0 ≤ B / P.w := by positivity
  have num := step_num r3 h0.le (by linarith) κ0.le κ1 p0 p2 rfl χ0.le C1 E.E0_nonneg e1 e2 e3 (le_max_left _ _) G0 G1 hBm hBR rows hH1 hH hY
    (s1.trans (by gcongr)) hb b0
  refine ⟨1 - P.E0 x * sl, ?_, ?_⟩
  · have : |1 - P.E0 x * sl - 1| = P.E0 x * |sl| := by
      rw [show 1 - P.E0 x * sl - 1 = -(P.E0 x * sl) by ring, abs_neg, abs_mul, abs_of_nonneg E.E0_nonneg]
    rw [this]
    calc _ ≤ 1 * (b₅ / P.w) := mul_le_mul e1 s1 (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; gcongr
  · have c1 : ∑ i, P.pr x i * P.SS (P.child κ x i) =
        ∑ i, P.pr x i * ∑ l, P.XX (P.child κ x i) l - r * P.B (x.m - 1) (x.D + κ * P.h * P.pp x) := by
      have : ∀ i, P.pr x i * P.SS (P.child κ x i) = P.pr x i * ∑ l, P.XX (P.child κ x i) l -
          r * P.B (x.m - 1) (x.D + κ * P.h * P.pp x) * P.pr x i := fun i => by
        change P.pr x i * (∑ l, P.XX (P.child κ x i) l - r * P.B (x.m - 1) (x.D + κ * P.h * P.pp x)) = _; ring
      simp_rw [this]
      rw [sum_sub_distrib, ← mul_sum, pr_sum, mul_one]
    have c2 : P.gam x = P.h * P.pp x * P.E0 x + P.E0 x * max 0 (P.g (x.m - 1) x.D) + P.pp x * P.G (x.m - 1) x.D := by
      unfold Dat.gam; rw [max_eq_right G0]
    have c3 : 30 * r * erz B C P + 5 * r * C * P.chi ≤ 1000 * r * (B + C) * P.chi := by
      unfold erz
      have : 0 ≤ r * (B * P.chi) := by positivity
      have : 0 ≤ r * (C * P.chi) := by positivity
      linarith
    rw [c1, c2]
    unfold Dat.SS
    linarith

end Env

/-- **Lemma 12** (one step of the descent), with the factor `A`. The restriction `D ≤ d + εt` is that of `B_raise`. -/
theorem desc_step (r : ℕ) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ Ev r fun P =>
    ∀ x : Nd r, P.Ok x → x.D ≤ P.d + P.ep * P.t → ∃ A : ℝ, |A - 1| ≤ C / P.w ∧
      A * P.SS x + c * P.gam x ≤ ∑ i, P.pr x i * P.SS (P.child κ x i) + (P.w ^ 30)⁻¹ := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, one_pos, fun κ _ _ => ⟨1, 1, one_pos, le_rfl, Ev.of fun P => absurd P.r3 hr⟩⟩
  obtain ⟨κ₀, C₀, k0, hC₀, hbr⟩ := B_raise r
  obtain ⟨C, hC, henv⟩ := env r hr
  obtain ⟨B, hB, hsh⟩ := sh r
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨min (min κ₀ (1 / (2 * C₀))) (1 / 2), by positivity, fun κ κ0 hκ => ?_⟩
  have k1 : κ ≤ κ₀ := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : C₀ * κ ≤ 1 / 2 := by
    have : κ ≤ 1 / (2 * C₀) := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have k3 : κ ≤ 1 / 2 := hκ.trans (min_le_right _ _)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = κ / (25600 * r * (B + C)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have ha : 3200 * r * era B C δ ≤ κ := by
    refine le_of_eq ?_
    unfold era; rw [hδ]; field_simp; norm_num
  have hd : 1000 * r * C * δ ≤ 1 := by
    have : 1000 * r * C * δ ≤ 3200 * r * era B C δ := by
      unfold era
      have a1 : 0 ≤ r * C * δ := by positivity
      have a2 : 0 ≤ r * B * δ := by positivity
      linarith
    linarith
  refine ⟨κ / 80, B, by positivity, hB, ((((henv δ δ0 hd).and hsh).and hbr).and (ev_t r (1000 * r * (B + C)))).imp
    fun P ⟨⟨⟨E, S⟩, hbr⟩, ht⟩ x hx hD => ?_⟩
  have hG := (E.env_at hx hD).2.1
  obtain ⟨p0, -⟩ := E.pp_mem hx
  have hBR := hbr κ (P.pp x) x.D κ0.le k1 p0 (E.pp2 hx) hx.D0 hD _ (E.win_pred hx)
  obtain ⟨A, a1, a2⟩ := E.step S hx κ0 k3 ha hD (hBR.trans (by
    have := mul_le_mul_of_nonneg_right k2 (mul_nonneg p0 hG); linarith))
  refine ⟨A, a1, ?_⟩
  have w0 := E.N.w0
  have : 1000 * r * (B + C) * P.chi ≤ (P.w ^ 30)⁻¹ := by
    have h1 : P.chi ≤ (P.w ^ 31)⁻¹ := E.N.chi_le 31 (by norm_num)
    calc _ ≤ P.w * (P.w ^ 31)⁻¹ := mul_le_mul (ht.trans E.N.tw) h1 E.N.chi0.le w0.le
      _ = _ := by field_simp
  linarith

end Corner
