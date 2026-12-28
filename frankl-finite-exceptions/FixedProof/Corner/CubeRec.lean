module

public import FixedProof.Corner.MainBd
public import FixedProof.Corner.CubeRecover

@[expose] public section

/-! **Proposition 19** for the data `P : Dat r` of the shared interface. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

set_option maxHeartbeats 800000 in
theorem near_of (r : ℕ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) : Ev r fun P => ∀ m K : ℕ, m = P.t + r * K →
    |(m : ℝ) - P.w| ≤ P.et * P.w →
    Cube.Near r P.n P.t P.d m K P.h ε A ((K : ℝ) / m) (((P.d : ℝ) - K) / (P.n - m)) := by
  obtain ⟨C, hC, h1⟩ := dat_bounds r
  have C0 : 0 < C := by linarith
  refine ((h1.and (ev_et r (show 0 < min (1 / (100 * C)) (min (ε / (100 * C)) (1 / (4 * A * C + 1))) by positivity)))).imp ?_
  rintro P ⟨⟨h0, hsg, ha, hb, -, hw, -, hnw, tw, -, -, -, hlog, -⟩, s0, s1, s2, s3, -, -⟩ m K hmK hm
  have e1 : P.et * (100 * C) ≤ 1 := by
    have := s3.trans (min_le_left _ _); rwa [le_div_iff₀ (by positivity)] at this
  have e2 : P.et * (100 * C) ≤ ε := by
    have := s3.trans ((min_le_right _ _).trans (min_le_left _ _)); rwa [le_div_iff₀ (by positivity)] at this
  have e3 : P.et * (4 * A * C + 1) ≤ 1 := by
    have := s3.trans ((min_le_right _ _).trans (min_le_right _ _)); rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨h, hh⟩ : ∃ h, h = P.h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = P.et := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = P.w := ⟨_, rfl⟩
  have hse : P.h ≤ P.et := hsg.trans (s1.trans s2)
  have hsg2 := s1.trans s2
  rw [← hh] at h0 hsg hse ha hb hw hnw hlog ⊢
  rw [← hs] at e1 e2 e3 hse hm hsg2
  rw [← hw'] at hw hnw tw hlog hm
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast P.r3
  have r0 : (0:ℝ) < r := by linarith
  have t3 : (3:ℝ) ≤ P.t := by exact_mod_cast P.t3
  have w3 : 3 ≤ w := t3.trans tw
  have w0 : 0 < w := by linarith
  have sp : 0 < s := h0.trans_le hse
  have Cs : C * s ≤ 1 / 100 := by linarith
  have ss : s ≤ C * s := le_mul_of_one_le_left sp.le hC
  have Ch : C * h ≤ C * s := mul_le_mul_of_nonneg_left hse C0.le
  have Ce : C * s ≤ ε / 100 := by linarith
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  have sw : s * w ≤ w / 100 := by have := mul_le_mul_of_nonneg_right (ss.trans Cs) w0.le; linarith
  have Chw : C * h * w ≤ w / 100 := by have := mul_le_mul_of_nonneg_right (Ch.trans Cs) w0.le; linarith
  have m0 : (0:ℝ) < m := by linarith
  have nm : 9 / 10 * w ≤ P.n - m := by linarith
  have nm0 : (0:ℝ) < P.n - m := by linarith
  have mKr : (m:ℝ) = P.t + r * K := by exact_mod_cast hmK
  have wt := P.wt; have wd := P.wd
  rw [← hw'] at wt wd
  obtain ⟨β, hβ⟩ : ∃ β, β = P.b - 1 / r := ⟨_, rfl⟩
  rw [show P.b - 1 / r - h = β - h by rw [hβ]] at hb
  have ch2 : C * h ^ 2 ≤ ε / 100 * h := by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (Ch.trans Ce) h0.le
  have ch3 : C * h ^ 2 ≤ 1 / 100 * h := by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (Ch.trans Cs) h0.le
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have b0 : 0 < β := by linarith
  have dK : (P.d:ℝ) - K = (P.n - m) * (1 / r) + (P.n - w) * β := by
    have : (K:ℝ) = (m - P.t) / r := by rw [eq_div_iff r0.ne']; linarith
    rw [this, ← wd, show P.b = β + 1 / r by rw [hβ]; ring]
    have : P.a = (1 - P.t / w) / r := by rw [eq_div_iff r0.ne', eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff w0.ne']; linarith
    rw [this]; field_simp; ring
  have nw : 0 ≤ (P.n - w) * β := mul_nonneg (by linarith) b0.le
  have hKd : K ≤ P.d := by
    have : (K:ℝ) ≤ P.d := by
      have : 0 < (P.n - (m:ℝ)) * (1 / r) := by positivity
      linarith
    exact_mod_cast this
  have wh2 : 0 ≤ w * h ^ 2 := by positivity
  have L1 : 1 ≤ Real.log w := by
    rw [Real.le_log_iff_exp_le w0]; linarith [Real.exp_one_lt_d9]
  have lw : Real.log w ≤ C * s * (w * h ^ 2) := by
    refine hlog.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ C0.le) wh2)
    rw [sq]
    calc P.sg * P.sg ≤ 1 * s := mul_le_mul (by linarith) hsg2 s0.le zero_le_one
      _ = s := one_mul s
  have key : 4 * A * (C * s * (w * h ^ 2)) ≤ w * h ^ 2 := by
    calc _ = (s * (4 * A * C)) * (w * h ^ 2) := by ring
      _ ≤ 1 * (w * h ^ 2) := mul_le_mul_of_nonneg_right (by linarith) wh2
      _ = _ := one_mul _
  have mh : w * h ^ 2 ≤ 2 * (m * h ^ 2) := by
    have := mul_le_mul_of_nonneg_right (show w ≤ 2 * m by linarith) (sq_nonneg h); linarith
  have Al := mul_le_mul_of_nonneg_left lw (show 0 ≤ 4 * A by linarith)
  exact {
    r3 := P.r3
    h0 := h0
    h1 := by linarith
    mK := hmK
    mn := Nat.cast_lt.mp (show (m:ℝ) < P.n by linarith)
    Kd := hKd
    xm := by field_simp
    ym := by field_simp
    hx := by
      have e : 1 / (r:ℝ) - K / m - h = (P.t / (r * h) - w) * (h / m) + h * (w - m) / m := by
        have : (K:ℝ) = (m - P.t) / r := by rw [eq_div_iff r0.ne']; linarith
        rw [this]; field_simp; ring
      obtain ⟨u1, u2⟩ := abs_le.mp hw
      rw [e, ← mul_div_assoc, ← add_div, abs_div, abs_of_pos m0, div_le_iff₀ m0, abs_le]
      have g1 := mul_le_mul_of_nonneg_right u1 h0.le
      have g2 := mul_le_mul_of_nonneg_right u2 h0.le
      have g3 := mul_le_mul_of_nonneg_right m1 h0.le
      have g4 := mul_le_mul_of_nonneg_right m2 h0.le
      have g5 : C * h * w * h ≤ ε / 100 * w * h := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Ch.trans Ce) w0.le) h0.le
      have g6 : s * w * h ≤ ε / 100 * w * h := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ss.trans Ce) w0.le) h0.le
      have g7 : ε * h * (w / 2) ≤ ε * h * m := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have g8 : 0 < ε * h * w := by positivity
      constructor <;> linarith
    hy := by
      have e : ((P.d:ℝ) - K) / (P.n - m) - 1 / r - h = (β - h) + (m - w) * β / (P.n - m) := by
        rw [dK]; field_simp; ring
      have g1 : |(m - w) * β / (P.n - m)| ≤ 3 / 100 * ε * h := by
        rw [abs_div, abs_of_pos nm0, div_le_iff₀ nm0, abs_mul, abs_of_pos b0]
        have g8 : 0 < ε * h * w := by positivity
        calc _ ≤ s * w * (2 * h) := mul_le_mul hm (by linarith) b0.le (by positivity)
          _ ≤ ε / 100 * w * (2 * h) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ss.trans Ce) w0.le) (by linarith)
          _ ≤ 3 / 100 * ε * h * (9 / 10 * w) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left nm (by positivity)
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add hb g1).trans ?_)
      have : 0 < ε * h := by positivity
      linarith
    mm := by linarith
    a1 := by
      have := mul_le_mul_of_nonneg_left L1 (show 0 ≤ 4 * A by linarith)
      linarith
    a2 := by
      have h2 : Real.log m ≤ 2 * Real.log w := by
        rw [show 2 * Real.log w = Real.log (w * w) by rw [Real.log_mul w0.ne' w0.ne']; ring]
        exact Real.log_le_log m0 (by nlinarith)
      have := mul_le_mul_of_nonneg_left h2 hA
      linarith }

/-- **Proposition 19** (recovery) -/
theorem recovery (r : ℕ) : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 / 4 ∧ Ev r fun P => ∀ m K : ℕ, m = P.t + r * K →
    |(m : ℝ) - P.w| ≤ P.et * P.w → ∀ D : Fin r → Finset (Finset ℕ), Rows P.n P.t P.d D → (∀ i j, Out P.n j (D i)) →
    (ball P.n P.d m K).card ^ r ≤ ∏ i, (D i).card →
    (∀ i, (((layer P.n P.d m K).filter fun A => A ∉ D i).card : ℝ) ≤ ζ * (layer P.n P.d m K).card) →
    ∀ i, D i = ball P.n P.d m K := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1 / 5, by norm_num, by norm_num, Ev.of fun P => absurd P.r3 hr⟩
  obtain ⟨ζ, h0, h1, A₀, h⟩ := Cube.recover_near r hr
  have r0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨ζ, h0, h1, (near_of r (show 0 < 1 / (10000 * (r:ℝ)) by positivity) (le_max_left 0 A₀)).imp fun P hP m K hmK hm D hD hO hp hmiss => ?_⟩
  exact h _ _ _ _ _ _ _ _ _ _ (hP m K hmK hm) le_rfl (le_max_right _ _) D hD (fun i => hO i m) hp hmiss

end Corner
