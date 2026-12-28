module

public import FixedProof.Corner.CalcRho

@[expose] public section

/-! The radius `P.rad` inverts `P.F`, and `P.H` is a `Sol`, twice differentiable. -/
open Finset Filter Topology
namespace Corner

theorem Sys.pf_pos {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ}
    (hz : z ∈ Set.Ioo (A + t + 1) B) : 0 < pf t W Φ z :=
  sum_pos (fun l hl => mul_pos (S.om_pos hz (Nat.le_of_lt (mem_range.1 hl)))
    ((div_pos S.h0 S.C0).trans_le (S.lo _ (S.mem_l hz (Nat.le_of_lt (mem_range.1 hl)))))) ⟨0, by simp⟩

theorem Sys.dlat' {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ}
    (hy : y ∈ Set.Ioo (A + t + 1) B) : HasDerivAt (lat t W) (pf t W Φ y * W y) y := by
  have : HasDerivAt (fun y => ∑ l ∈ range (t + 1), W (y - l)) (∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) y :=
    HasDerivAt.fun_sum fun l hl => Sys.shift l (S.dW _ (S.mem_l hy (Nat.le_of_lt (mem_range.1 hl))))
  refine this.congr_deriv ?_
  rw [pf, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have := (S.pos _ (S.mem_z hy)).ne'
  rw [om]; field_simp

section
variable {r : ℕ} {K : ℝ} {P : Dat r} {m : ℕ} {D : ℝ} (wf : WF K P m D)
include wf

theorem WF.dF {y : ℝ} (hy : |y - P.x m| ≤ 6 * P.et * P.t) :
    HasDerivAt (P.F m D) (pf P.t (P.W m D) (f0 m (P.n - m : ℕ) D) y * P.W m D y) y := wf.S.dlat' (wf.mem y hy)

theorem WF.fpos {y : ℝ} (hy : |y - P.x m| ≤ 6 * P.et * P.t) :
    0 < pf P.t (P.W m D) (f0 m (P.n - m : ℕ) D) y * P.W m D y :=
  mul_pos (wf.S.pf_pos (wf.mem y hy)) (wf.S.pos _ (wf.S.mem_z (wf.mem y hy)))

theorem WF.mono : StrictMonoOn (P.F m D) (Set.Icc (P.x m - 6 * P.et * P.t) (P.x m + 6 * P.et * P.t)) := by
  have h : ∀ y ∈ Set.Icc (P.x m - 6 * P.et * P.t) (P.x m + 6 * P.et * P.t), |y - P.x m| ≤ 6 * P.et * P.t := fun y hy => by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (wf.dF (h y hy)).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Icc] at hy
  have := h y ⟨hy.1.le, hy.2.le⟩
  rw [(wf.dF this).deriv]; exact wf.fpos this

theorem WF.lt {y z : ℝ} (hy : |y - P.x m| ≤ 6 * P.et * P.t) (hz : |z - P.x m| ≤ 6 * P.et * P.t) :
    P.F m D y < P.F m D z ↔ y < z := by
  have := abs_le.1 hy; have := abs_le.1 hz
  exact wf.mono.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

theorem WF.et0 : 0 < P.et * P.t := by linarith [wf.eb]

theorem WF.rad_eq {y : ℝ} (hy : |y - P.x m| ≤ 3 * P.et * P.t) : P.rad m D (P.F m D y) = y := by
  have h : ∃ z, |z - P.x m| ≤ 3 * P.et * P.t ∧ P.F m D z = P.F m D y := ⟨y, hy, rfl⟩
  have w : ∀ z, |z - P.x m| ≤ 3 * P.et * P.t → |z - P.x m| ≤ 6 * P.et * P.t := fun z hz => hz.trans (by linarith [wf.et0])
  rw [Dat.rad, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  rcases lt_trichotomy h.choose y with h3 | h3 | h3
  · have := (wf.lt (w _ h1) (w _ hy)).2 h3; linarith
  · exact h3
  · have := (wf.lt (w _ hy) (w _ h1)).2 h3; linarith

/-- values between two radii are taken -/
theorem WF.surj {a b N : ℝ} (hab : a ≤ b) (ha : |a - P.x m| ≤ 3 * P.et * P.t) (hb : |b - P.x m| ≤ 3 * P.et * P.t)
    (h1 : P.F m D a ≤ N) (h2 : N ≤ P.F m D b) : P.F m D (P.rad m D N) = N ∧ P.rad m D N ∈ Set.Icc a b := by
  have w : ∀ z ∈ Set.Icc a b, |z - P.x m| ≤ 3 * P.et * P.t := fun z hz => by
    have := abs_le.1 ha; have := abs_le.1 hb; rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have cont : ContinuousOn (P.F m D) (Set.Icc a b) := fun y hy =>
    (wf.dF ((w y hy).trans (by linarith [wf.et0]))).continuousAt.continuousWithinAt
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hab cont ⟨h1, h2⟩
  rw [wf.rad_eq (w y hy)]; exact ⟨rfl, hy⟩

theorem WF.drad {y : ℝ} (hy : |y - P.x m| < 3 * P.et * P.t) :
    HasDerivAt (P.rad m D) (pf P.t (P.W m D) (f0 m (P.n - m : ℕ) D) y * P.W m D y)⁻¹ (P.F m D y) := by
  have hy6 : |y - P.x m| ≤ 6 * P.et * P.t := hy.le.trans (by linarith [wf.et0])
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in 𝓝 (P.F m D y), P.F m D (P.rad m D N) = N ∧ |P.rad m D N - y| ≤ ε := by
    intro ε hε
    set ε' := min ε ((3 * P.et * P.t - |y - P.x m|)) with h'
    have e0 : 0 < ε' := lt_min hε (by linarith)
    have e1 : ε' ≤ 3 * P.et * P.t - |y - P.x m| := min_le_right _ _
    have b : ∀ z, |z - y| ≤ ε' → |z - P.x m| ≤ 3 * P.et * P.t := fun z hz => by
      have : z - P.x m = (z - y) + (y - P.x m) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have b1 := b (y - ε') (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos e0])
    have b2 := b (y + ε') (by rw [add_sub_cancel_left, abs_of_pos e0])
    have w : ∀ z, |z - P.x m| ≤ 3 * P.et * P.t → |z - P.x m| ≤ 6 * P.et * P.t := fun z hz => hz.trans (by linarith [wf.et0])
    have l1 := (wf.lt (w _ b1) hy6).2 (by linarith)
    have l2 := (wf.lt hy6 (w _ b2)).2 (by linarith)
    filter_upwards [Ioo_mem_nhds l1 l2] with N hN
    obtain ⟨h1, h2⟩ := wf.surj (by linarith) b1 b2 hN.1.le hN.2.le
    refine ⟨h1, ?_⟩
    have : ε' ≤ ε := min_le_left _ _
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have e : P.rad m D (P.F m D y) = y := wf.rad_eq hy.le
  refine HasDerivAt.of_local_left_inverse (f := P.F m D) ?_ (by rw [e]; exact wf.dF hy6) (wf.fpos hy6).ne' ((key 1 one_pos).mono fun N h => h.1)
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [key (ε / 2) (by linarith)] with N hN
  rw [e, Real.dist_eq]; linarith [hN.2]
end

namespace Hc
variable {r : ℕ} {K : ℝ}

theorem wmem (c : Hc r K) {y : ℝ} (hy : |y - c.z| ≤ 2) : y ∈ Set.Ioo (c.cf.A + c.cf.t + 1) c.cf.B := c.mem hy

/-- the exact equation -/
theorem Fs_eq (c : Hc r K) : c.P.F c.s c.D c.z = c.P.F (c.s + 1) c.D c.z
    + Rs c.P.t (c.P.W (c.s + 1) c.D) c.al c.be c.D c.z * c.P.W (c.s + 1) c.D c.z := by
  have t0 : (0:ℝ) ≤ c.P.t := Nat.cast_nonneg _
  have h1 := c.ob (y := c.z) (by linarith) (by linarith)
  have h2 := c.ob (y := c.z - (c.P.t + 1 : ℕ)) (by push_cast; linarith) (by push_cast; linarith)
  have hW := c.wf.S.pos _ c.cf.hz
  have := Rs_eq c.P c.sn (D := c.D) (z := c.z) hW.ne' (by have := c.be; exact ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    (ne_of_gt (lt_of_lt_of_le (by norm_num) h2))
  have e : Rs c.P.t (c.P.W (c.s + 1) c.D) c.al c.be c.D c.z = Rs c.P.t (c.P.W (c.s + 1) c.D) (1 / ((c.s + 1 : ℕ) : ℝ))
    (1 / ((c.P.n:ℝ) - c.s)) c.D c.z := rfl
  rw [e]; linarith

theorem KKF (c : Hc r K) (x : ℝ) : KK c.P.t (c.P.W (c.s + 1) c.D) c.z x * c.P.W (c.s + 1) c.D c.z
    = c.P.F (c.s + 1) c.D (c.z + x) - c.P.F (c.s + 1) c.D c.z := by
  have hW := (c.wf.S.pos _ c.cf.hz).ne'
  have : (c.P.F (c.s + 1) c.D (c.z + x) - c.P.F (c.s + 1) c.D c.z) = lat c.P.t (c.P.W (c.s + 1) c.D) (c.z + x) - lat c.P.t (c.P.W (c.s + 1) c.D) c.z := rfl
  rw [KK, this]; exact div_mul_cancel₀ _ hW

theorem H_ex (r : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ E : ℝ, 1 ≤ E ∧ ∀ c : Hc r K, E * c.cf.e ≤ 1 →
    |c.z - c.P.x (c.s + 1)| ≤ 5 / 2 * c.P.et * c.P.t → c.P.H c.s c.D c.z ∈ Set.Icc (0:ℝ) 1 ∧
    c.P.F (c.s + 1) c.D (c.z + c.P.H c.s c.D c.z) = c.P.F c.s c.D c.z ∧
    KK c.P.t (c.P.W (c.s + 1) c.D) c.z (c.P.H c.s c.D c.z) = Rs c.P.t (c.P.W (c.s + 1) c.D) c.al c.be c.D c.z := by
  obtain ⟨E1, hE1, H1⟩ := Rs_near r K hK
  obtain ⟨E2, hE2, H2⟩ := Cf.KK_near K hK
  refine ⟨20 * (E1 + E2 + K) * K, by nlinarith, fun c he hz => ?_⟩
  have h0 := c.h0; have e0 := c.cf.e0; have he1 := c.cf.he; have r3 := c.r3
  have hh : c.cf.h = c.P.h := rfl
  rw [hh] at he1
  have h1 : c.P.h ≤ 1 := by have := c.cf.e1; linarith
  have g1 := abs_le.1 (H1 c).1
  have g2 := abs_le.1 (H2 c.cf 1 (by norm_num)).1
  have pl : c.P.h / K ≤ c.cf.Φ c.z := c.wf.S.lo _ c.cf.hz
  have pu : c.cf.Φ c.z ≤ K * c.P.h := c.wf.S.hi _ c.cf.hz
  have p0 : 0 < c.cf.Φ c.z := (div_pos h0 (by linarith)).trans_le pl
  have K0 : 0 < K := by linarith
  have he : (E1 + E2 + K) * (c.cf.e * K) ≤ 1 / 20 := by linarith
  have eK : 0 < c.cf.e * K := by positivity
  have eK1 : c.cf.e ≤ c.cf.e * K := le_mul_of_one_le_right e0.le hK
  have x1 := mul_pos (by linarith : 0 < E1) eK; have x2 := mul_pos (by linarith : 0 < E2) eK; have x3 := mul_pos K0 eK
  have s1 : E1 * (c.cf.e * c.P.h) ≤ 1 / 20 * (1 / K) := by
    rw [mul_one_div, le_div_iff₀ K0]
    have : E1 * (c.cf.e * c.P.h) * K ≤ E1 * (c.cf.e * 1) * K := by gcongr
    linarith
  have iK : 1 / K ≤ 1 / 100 * (1 / r) := by
    calc 1 / K ≤ 1 / (100 * r) := one_div_le_one_div_of_le (by positivity) c.wf.kr
      _ = _ := by field_simp
  have s2 : E2 * (c.cf.e * c.cf.h) ≤ 1 / 20 := by
    have : E2 * (c.cf.e * c.cf.h) ≤ E2 * (c.cf.e * 1) := by rw [hh]; gcongr
    have : E2 * c.cf.e ≤ E2 * (c.cf.e * K) := by gcongr
    linarith
  have s3 : K * c.P.h ≤ 1 / 20 := by
    have : K * c.P.h ≤ K * c.cf.e := by gcongr
    have : K * c.cf.e ≤ K * (c.cf.e * K) := by gcongr
    linarith
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  set q := (1:ℝ) / r
  have qF : 0 ≤ q * (1 + q) / 2 * c.cf.Φ c.z := by positivity
  have qF1 : q * (1 + q) / 2 * c.cf.Φ c.z ≤ 1 / 20 := by
    have : q * (1 + q) / 2 ≤ 1 := by nlinarith
    calc _ ≤ 1 * c.cf.Φ c.z := by gcongr
      _ ≤ _ := by linarith
  have k1 : (1:ℝ) - 1 / 20 ≤ KK c.P.t (c.P.W (c.s + 1) c.D) c.z 1 := by
    have : KK c.cf.t c.cf.W c.cf.z 1 = KK c.P.t (c.P.W (c.s + 1) c.D) c.z 1 := rfl
    rw [this] at g2
    have hzz : c.cf.z = c.z := rfl
    rw [hzz] at g2
    norm_num at g2; linarith [g2.1]
  have hW := c.wf.S.pos _ c.cf.hz
  have hzz : c.cf.z = c.z := rfl
  rw [hzz] at hW
  have eq1 := c.Fs_eq
  have hR0 : 1 / 20 * (1 / K) ≤ q := by linarith
  have hF1 : c.P.F (c.s + 1) c.D c.z ≤ c.P.F c.s c.D c.z := by
    rw [eq1]; have : 0 ≤ Rs c.P.t (c.P.W (c.s + 1) c.D) c.al c.be c.D c.z := by linarith [g1.1]
    linarith [mul_nonneg this hW.le]
  have hF2 : c.P.F c.s c.D c.z ≤ c.P.F (c.s + 1) c.D (c.z + 1) := by
    have h3 := c.KKF 1
    have h4 : Rs c.P.t (c.P.W (c.s + 1) c.D) c.al c.be c.D c.z ≤ KK c.P.t (c.P.W (c.s + 1) c.D) c.z 1 := by linarith [g1.2]
    have h5 := mul_le_mul_of_nonneg_right h4 hW.le
    linarith
  have eb := c.wf.eb
  have z1 : |c.z - c.P.x (c.s + 1)| ≤ 3 * c.P.et * c.P.t := by linarith
  have z2 : |c.z + 1 - c.P.x (c.s + 1)| ≤ 3 * c.P.et * c.P.t := by
    have : c.z + 1 - c.P.x (c.s + 1) = (c.z - c.P.x (c.s + 1)) + 1 := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_one]; linarith
  obtain ⟨a1, a2⟩ := c.wf.surj (by linarith) z1 z2 hF1 hF2
  have hH : c.z + c.P.H c.s c.D c.z = c.P.rad (c.s + 1) c.D (c.P.F c.s c.D c.z) := by rw [Dat.H]; ring
  refine ⟨⟨by linarith [a2.1], by linarith [a2.2]⟩, by rw [hH]; exact a1, ?_⟩
  have h3 := c.KKF (c.P.H c.s c.D c.z)
  rw [hH, a1, eq1, add_sub_cancel_left] at h3
  exact mul_right_cancel₀ hW.ne' h3

end Hc
end Corner
