module

public import FixedProof.Corner.CalcFac

@[expose] public section

/-! `H` Lipschitz, `g` monotone. `H_facts`, `g_facts`, `F_mono`. -/
open Finset
namespace Corner
variable {r : ℕ} {C₀ K E δ : ℝ} {P : Dat r}

namespace Fac
variable (F : Fac C₀ K E δ P) (hδ : δ ≤ 1 / 2000)
include F
theorem r3 : (3:ℝ) ≤ r := F.B.r3
theorem h0 : 0 < P.h := F.B.h0
theorem w0 : 0 < P.w := F.B.w0
theorem e0 : 0 < P.et := F.B.t0
theorem θ0 : 0 < P.h / P.w := div_pos F.h0 F.w0
include hδ
theorem ew : 100 ≤ P.et * P.w := (F.eb (hδ.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left F.B.tw F.e0.le)

theorem win0 {s : ℕ} {D : ℝ} (h : P.Win s D) : W3 P s D := by
  have := F.ew hδ; have := F.eb (hδ.trans (by norm_num))
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.trans (by linarith), h2, h3.trans (by linarith)⟩

theorem win1 {s : ℕ} {D : ℝ} (h : P.Win s D) : W3 P (s + 1) D := by
  have := F.ew hδ; have := F.eb (hδ.trans (by norm_num))
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := abs_le.1 h1
  exact ⟨by push_cast; rw [abs_le]; constructor <;> linarith, h2, h3.trans (by linarith)⟩

theorem win2 {s : ℕ} {D : ℝ} (h : P.Win s D) : W3 P (s + 1 + 1) D := by
  have := F.ew hδ; have := F.eb (hδ.trans (by norm_num))
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := abs_le.1 h1
  exact ⟨by push_cast; rw [abs_le]; constructor <;> linarith, h2, h3.trans (by linarith)⟩

omit hδ in
theorem xx (s : ℕ) : 0 ≤ P.x (s + 1) - P.x s ∧ P.x (s + 1) - P.x s ≤ 1 / 3 := by
  have := F.r3
  rw [x_succ, add_sub_cancel_left]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) this⟩

theorem rk {s : ℕ} {z : ℝ} (h : P.Rk s z) : |z - P.x (s + 1)| < 5 / 2 * P.et * P.t := by
  have := F.eb (hδ.trans (by norm_num)); have := F.xx s
  have h := abs_le.1 (show |z - P.x s| ≤ _ from h)
  rw [abs_lt]; constructor <;> linarith

theorem rkx (s : ℕ) : P.Rk s (P.x s) := by
  have := F.eb (hδ.trans (by norm_num))
  show |P.x s - P.x s| ≤ _
  rw [sub_self, abs_zero]; linarith

omit hδ in
theorem dH {s : ℕ} {D : ℝ} (h : W3 P (s + 1) D) {z : ℝ} (hz : |z - P.x (s + 1)| < 5 / 2 * P.et * P.t) :
    HasDerivAt (P.H s D) (P.Hd s D z) z ∧ HasDerivAt (P.Hd s D) (P.Hdd s D z) z ∧ |P.Hd s D z| ≤ 2 / P.w := by
  have d := dHs F.K1 (F.wf h) (fun z hz => F.hf h hz) hz
  refine ⟨d.1, d.2, ?_⟩
  have w := F.wf h
  have w0 := F.w0
  let c : Hc r K := ⟨P, s, D, z, w, hz.le.trans (by have := w.et0; linarith)⟩
  have n := (F.hf h hz.le).near1
  have a1 : P.al s ≤ 2 * (1 / P.w) := c.im
  have b1 : P.be' s ≤ 2 * (1 / P.w) := c.iN
  have a0 : 0 < P.al s := c.al0
  have b0 : 0 < P.be' s := c.be'0
  have e : E * (P.et * (1 / P.w)) ≤ 1 / 16 * (1 / P.w) := by
    calc _ = 16 * E * P.et * (1 / 16 * (1 / P.w)) := by ring
      _ ≤ 1 * (1 / 16 * (1 / P.w)) := by gcongr; exact F.Ee
      _ = _ := one_mul _
  have n := abs_le.1 (n.trans e)
  have u : 0 < 1 / P.w := by positivity
  rw [div_eq_mul_one_div 2, abs_le]; constructor <;> linarith

omit hδ in
theorem lip {s : ℕ} {D : ℝ} (h : W3 P (s + 1) D) {z z' : ℝ} (hz : |z - P.x (s + 1)| < 5 / 2 * P.et * P.t)
    (hz' : |z' - P.x (s + 1)| < 5 / 2 * P.et * P.t) : |P.H s D z - P.H s D z'| ≤ 2 / P.w * |z - z'| := by
  have cv : Convex ℝ {y : ℝ | |y - P.x (s + 1)| < 5 / 2 * P.et * P.t} := by
    have : {y : ℝ | |y - P.x (s + 1)| < 5 / 2 * P.et * P.t} = Metric.ball (P.x (s + 1)) (5 / 2 * P.et * P.t) := by
      ext y; simp [Real.dist_eq]
    rw [this]; exact convex_ball _ _
  have := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := P.H s D) (f' := P.Hd s D) (C := 2 / P.w)
    (fun y hy => (F.dH h hy).1.hasDerivWithinAt) (fun y hy => by rw [Real.norm_eq_abs]; exact (F.dH h hy).2.2) hz' hz
  simpa [Real.norm_eq_abs] using this

/-- `g` in the width -/
theorem gs' {s : ℕ} {D : ℝ} (h1 : W3 P (s + 1) D) (h2 : W3 P (s + 1 + 1) D) : r * (P.h / P.w) / 16 ≤ P.g s D - P.g (s + 1) D ∧
    P.g s D - P.g (s + 1) D ≤ 5 * (r * (P.h / P.w)) := by
  have a := F.step h1 h2 (F.rk hδ (F.rkx hδ s)).le
  rw [← x_succ] at a
  have r0 : (0:ℝ) < r := by linarith [F.r3]
  have e : P.g s D - P.g (s + 1) D = r * (P.H (s + 1) D (P.x (s + 1)) - P.H s D (P.x s)) := by rw [Dat.g, Dat.g]; ring
  rw [e]
  have a1 := mul_le_mul_of_nonneg_left a.1 r0.le; have a2 := mul_le_mul_of_nonneg_left a.2 r0.le
  constructor <;> linarith

theorem gs {s : ℕ} {D : ℝ} (h : P.Win s D) : r * (P.h / P.w) / 16 ≤ P.g s D - P.g (s + 1) D ∧
    P.g s D - P.g (s + 1) D ≤ 5 * (r * (P.h / P.w)) := F.gs' hδ (F.win1 hδ h) (F.win2 hδ h)

/-- `g` in `D` -/
theorem gD {s : ℕ} {D D' : ℝ} (h : P.Win s D) (h' : P.Win s D') (hD : D ≤ D') : 0 ≤ P.g s D - P.g s D' ∧
    P.g s D - P.g s D' ≤ 2 * r * ((D' - D) / P.w) := by
  have e' : D + (D' - D) = D' := by ring
  have a := F.rais (F.win1 hδ h) (by rw [e']; exact F.win1 hδ h') (by linarith) (F.rk hδ (F.rkx hδ s)).le
  rw [e'] at a
  have r0 : (0:ℝ) < r := by linarith [F.r3]
  have e : P.g s D - P.g s D' = r * (P.H s D' (P.x s) - P.H s D (P.x s)) := by rw [Dat.g, Dat.g]; ring
  rw [e]
  have a1 := mul_le_mul_of_nonneg_left a.1 r0.le; have a2 := mul_le_mul_of_nonneg_left a.2.2 r0.le
  constructor <;> linarith

theorem win_mid {s j k : ℕ} {D : ℝ} (h : P.Win s D) (h' : P.Win k D) (h1 : s ≤ j) (h2 : j ≤ k) : P.Win j D := by
  have a := abs_le.1 h.1; have b := abs_le.1 h'.1
  have h1 : (s:ℝ) ≤ j := by exact_mod_cast h1
  have h2 : (j:ℝ) ≤ k := by exact_mod_cast h2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, h.2⟩

theorem gmono {s : ℕ} {D : ℝ} (h : P.Win s D) (k : ℕ) (h' : P.Win (s + k) D) :
    k * (r * (P.h / P.w) / 16) ≤ P.g s D - P.g (s + k) D ∧ P.g s D - P.g (s + k) D ≤ k * (5 * (r * (P.h / P.w))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := F.win_mid hδ h h' (Nat.le_add_right s k) (by omega)
    obtain ⟨a, b⟩ := ih hk
    obtain ⟨c, d⟩ := F.gs hδ hk
    push_cast
    rw [← add_assoc]
    constructor <;> linarith
end Fac

theorem F_mono (r : ℕ) : Ev r fun P => ∀ m D, P.Win m D →
    StrictMonoOn (P.F m D) (Set.Icc (P.x m - 3 * P.et * P.t) (P.x m + 3 * P.et * P.t)) := by
  obtain ⟨C₀, K, E, -, -, -, H⟩ := fac_ev r
  refine (H (1 / 2000) (by norm_num)).imp fun P F m D h => ?_
  have wf := F.wf (F.win0 le_rfl h)
  have := wf.et0
  exact wf.mono.mono (Set.Icc_subset_Icc (by linarith) (by linarith))

theorem H_facts (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D, P.Win s D → ∀ z, P.Rk s z →
    P.F (s + 1) D (z + P.H s D z) = P.F s D z ∧ |P.H s D z - 1 / r| ≤ C * P.et * P.h ∧
    ∀ z', P.Rk s z' → |P.H s D z - P.H s D z'| ≤ C * |z - z'| / P.w := by
  obtain ⟨C₀, K, E, -, -, hE, H⟩ := fac_ev r
  refine ⟨E + 2, by linarith, (H (1 / 2000) (by norm_num)).imp fun P F s D h z hz => ?_⟩
  have w1 := F.win1 le_rfl h
  have z1 := F.rk le_rfl hz
  have hf := F.hf w1 z1.le
  have w0 := F.w0; have h0 := F.h0; have e0 := F.e0
  refine ⟨hf.eq, hf.near.trans ?_, fun z' hz' => (F.lip w1 z1 (F.rk le_rfl hz')).trans ?_⟩
  · rw [← mul_assoc]; gcongr; linarith
  · rw [div_mul_eq_mul_div]; gcongr; linarith

theorem g_facts (r : ℕ) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ Ev r fun P =>
    (∀ s D, P.Win s D → P.Win (s + 1) D → c * P.h / P.w ≤ P.g s D - P.g (s + 1) D ∧
      P.g s D - P.g (s + 1) D ≤ C * P.h / P.w) ∧
    (∀ s D D', P.Win s D → P.Win s D' → D ≤ D' → 0 ≤ P.g s D - P.g s D' ∧ P.g s D - P.g s D' ≤ C * (D' - D) / P.w) := by
  obtain ⟨C₀, K, E, -, -, -, H⟩ := fac_ev r
  refine ⟨1 / 16, 5 * r + 1, by norm_num, by linarith [Nat.cast_nonneg (α := ℝ) r], (H (1 / 2000) (by norm_num)).imp fun P F => ⟨fun s D h _ => ?_, fun s D D' h h' hD => ?_⟩⟩
  · obtain ⟨a, b⟩ := F.gs le_rfl h
    have θ0 := F.θ0; have r3 := F.r3
    rw [mul_div_assoc, mul_div_assoc]
    constructor <;> nlinarith
  · obtain ⟨a, b⟩ := F.gD le_rfl h h' hD
    have r3 := F.r3
    have : 0 ≤ (D' - D) / P.w := div_nonneg (by linarith) F.w0.le
    rw [mul_div_assoc]
    exact ⟨a, by nlinarith⟩
end Corner
