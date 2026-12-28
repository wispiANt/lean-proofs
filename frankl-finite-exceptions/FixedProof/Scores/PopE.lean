module

public import FixedProof.Scores.PopD

@[expose] public section

/-! # Proposition 47, step (ii): `M(φ) = E T + o(1 + |E T|)` -/

open Finset LastTools
open scoped BigOperators Classical
namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the residual of the truncated equation -/
theorem resid {A b s σ θ μ x bk R : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ b) (hθ : 1 ≤ θ) (hσ : σ ^ 2 ≤ 1) (hs : θ ^ 2 * s ^ 2 ≤ 1) (hμ : μ ≤ 1 / 2) (hbk : Real.exp θ ≤ bk)
    (h : R ≤ A * ((x ^ 2 + σ ^ 2) / bk + b * Real.exp (θ ^ 2 * s ^ 2 / 2 - θ / 2) * Real.exp (θ * |x|))) : R ≤ 5 * b * A * Real.exp (-(θ * μ)) * Real.exp (θ * |x|) := by
  refine h.trans ?_
  have p1 : 1 ≤ Real.exp (θ * |x|) := Real.one_le_exp (by positivity)
  have p2 : x ^ 2 ≤ 2 * Real.exp (θ * |x|) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
    have h2 : Real.exp |x| ≤ Real.exp (θ * |x|) := Real.exp_le_exp.2 (le_mul_of_one_le_left (abs_nonneg x) hθ)
    rw [sq_abs] at h1; linarith [abs_nonneg x]
  have b0 : 0 < bk := (Real.exp_pos _).trans_le hbk
  have k1 : 1 / bk ≤ Real.exp (-(θ * μ)) := by
    calc 1 / bk ≤ 1 / Real.exp θ := one_div_le_one_div_of_le (Real.exp_pos _) hbk
      _ = Real.exp (-θ) := by rw [Real.exp_neg, one_div]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have k2 : Real.exp (θ ^ 2 * s ^ 2 / 2 - θ / 2) ≤ 2 * Real.exp (-(θ * μ)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    have e1 : Real.exp (θ ^ 2 * s ^ 2 / 2) ≤ 2 := by
      refine (Real.exp_le_exp.2 (by linarith : θ ^ 2 * s ^ 2 / 2 ≤ 1 / 2)).trans ?_
      have : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact le_of_sq_le_sq this (by norm_num)
    exact mul_le_mul e1 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by norm_num)
  set X := Real.exp (θ * |x|)
  set Y := Real.exp (-(θ * μ))
  have Y0 : 0 < Y := Real.exp_pos _
  have e1 : (x ^ 2 + σ ^ 2) / bk ≤ 3 * X * Y := by
    calc _ = (x ^ 2 + σ ^ 2) * (1 / bk) := by ring
      _ ≤ (3 * X) * Y := by gcongr; linarith
  have e2 : b * Real.exp (θ ^ 2 * s ^ 2 / 2 - θ / 2) * X ≤ b * (2 * Y) * X := by gcongr
  have e3 : 3 * X * Y ≤ b * (3 * X * Y) := le_mul_of_one_le_left (by positivity) hb
  calc _ ≤ A * (b * (3 * X * Y) + b * (2 * Y) * X) := by gcongr; linarith
    _ = _ := by ring

/-- the test function near and off `0` -/
theorem near_off {A θ μ x g σ q : ℝ} (hA : 0 ≤ A) (hθ : 1 ≤ θ) (hσ : σ ^ 2 ≤ q) (h1 : |g| ≤ A) (h2 : |g| ≤ A * (x ^ 2 + σ ^ 2)) :
    |g| ≤ A * (μ ^ 2 + q) + A * (Real.exp (-(θ * μ)) * Real.exp (θ * |x|)) := by
  have q0 : 0 ≤ q := (sq_nonneg _).trans hσ
  rcases le_total |x| μ with hx | hx
  · have : x ^ 2 ≤ μ ^ 2 := by rw [← sq_abs]; gcongr
    refine h2.trans ?_
    have : A * (x ^ 2 + σ ^ 2) ≤ A * (μ ^ 2 + q) := by gcongr
    have : 0 ≤ A * (Real.exp (-(θ * μ)) * Real.exp (θ * |x|)) := by positivity
    linarith
  · rw [← Real.exp_add]
    have : 1 ≤ Real.exp (-(θ * μ) + θ * |x|) := Real.one_le_exp (by nlinarith)
    have : A * 1 ≤ A * Real.exp (-(θ * μ) + θ * |x|) := by gcongr
    have : 0 ≤ A * (μ ^ 2 + q) := by positivity
    linarith

/-- the stationary variance -/
theorem stat_num {r Q : ℝ} (hr : 3 ≤ r) (hQ : 0 ≤ Q) : √((r - 2) / (r * (r - 1)) * Q) ^ 2 + (-(1 / (r - 1)) * √((r - 1) * Q / r ^ 2)) ^ 2 = √((r - 1) * Q / r ^ 2) ^ 2 := by
  have a1 : 0 < r - 1 := by linarith
  have a2 : 0 ≤ r - 2 := by linarith
  have a0 : 0 < r := by linarith
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp; ring

set_option maxHeartbeats 1000000 in
/-- **Step (ii) of Proposition 47**: `M(φ) - E T` in terms of `E |T - F(X_T)|`. -/
theorem phi_one (hr : 3 ≤ r) : ∃ A₁ : ℝ, 1 ≤ A₁ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → 5 * r ^ 2 * η ≤ 1 →
    ∀ {L : ℕ}, 1 ≤ L → 1200 * r ^ 3 * L ≤ m → ∀ {D : ℝ}, 1 ≤ D → D ≤ √(m : ℝ) → avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12 →
    ∀ {v : Fin n → ℝ}, Centred m v → normSq v ≤ D ^ 2 → ∀ {α : ℝ}, 1 ≤ α → (∀ x, |v x| ≤ α) → ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 / 2 →
    |Mfam r m d K L F (fun x => v x / √(m : ℝ)) (Sc.phi (lam r n m)) - avg n m fun σ => (cutoff r m d K L F σ : ℝ)| ≤
      A₁ * (D ^ 2 * (α / m + (12 * h + 24 * r * L / m) / √(m : ℝ)) + (μ ^ 2 + D ^ 2 / m) * avg n m (fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)|) +
        (L : ℝ) ^ 2 * Real.exp (-(√(m : ℝ) / D * μ))) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨A, A1, S⟩ := Sc.trunc (3 * (6 * r)) (10 * (6 * r + (6 * r) ^ 2)) (by positivity) (by positivity)
  have A0 : 0 ≤ A := by linarith
  refine ⟨2 ^ 21 * r ^ 5 * A, ?_, fun {n t u d m K h η F} c hη L hL hLm D hD1 hDm hD v hv hQ α hα hvα μ μ0 μ1 => ?_⟩
  · have : (1 : ℝ) ≤ r ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hLm' : 12 * r ^ 3 * L ≤ m := le_trans (by gcongr; norm_num) hLm
  have m0 := c.m0'
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have D0 : 0 < D := by linarith
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have r1 : 1 ≤ r := by omega
  set P := √(m : ℝ) with hP
  have P2 : P ^ 2 = m := Real.sq_sqrt m0.le
  set θ := P / D with hθ
  have θ1 : 1 ≤ θ := (one_le_div D0).2 hDm
  set Q := normSq v / m with hQd
  have Q0 : 0 ≤ Q := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) m0.le
  have Q1 : Q ≤ D ^ 2 / m := by rw [hQd]; gcongr
  have Dm : D ^ 2 / m ≤ 1 := by rw [div_le_one m0, ← P2]; gcongr
  have θQ : θ ^ 2 * Q ≤ 1 := by
    calc _ ≤ θ ^ 2 * (D ^ 2 / m) := by gcongr
      _ = 1 := by rw [hθ, div_pow, P2]; field_simp
  set s := √(((r : ℝ) - 2) / (r * (r - 1)) * Q) with hs
  set σ₀ := √(((r : ℝ) - 1) * Q / r ^ 2) with hσ₀
  have b0 : (0 : ℝ) < r - 1 := by linarith
  have b2 : (0 : ℝ) ≤ r - 2 := by linarith
  have s2 : s ^ 2 ≤ Q := by
    rw [hs, Real.sq_sqrt (by positivity)]
    refine mul_le_of_le_one_left Q0 ?_
    rw [div_le_one (by positivity)]; nlinarith
  have σ2 : σ₀ ^ 2 ≤ Q := by
    rw [hσ₀, Real.sq_sqrt (by positivity), mul_div_right_comm]
    refine mul_le_of_le_one_left Q0 ?_
    rw [div_le_one (by positivity)]; nlinarith
  have σ1 : σ₀ ≤ 1 := by
    have : σ₀ ^ 2 ≤ 1 ^ 2 := by linarith
    exact le_of_sq_le_sq this zero_le_one
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Real.exp θ) (by linarith : (1 : ℝ) < r - 1)
  obtain ⟨g, g1, g2, sm, tm, gb, res⟩ := S (Sc.phi_ev c.lam_pos.le c.lam_le) (by unfold Sc.phi; simp) (b := r - 1) (s := s) (σ := σ₀) (by linarith) (Real.sqrt_nonneg _) σ1
    (stat_num r3 Q0) k
  have a := c.lemma43a hη hL hLm hD1 hDm hD hv hQ hα hvα sm tm
  set Ψ : ℝ → ℝ := fun x => g x + (r - 1) * PG (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) (normSq v / m) g x with hΨ
  -- the residual
  have rho : ∀ x, |Ψ x - (Sc.phi (lam r n m) x - 1)| ≤ 5 * r * A * Real.exp (-(θ * μ)) * Real.exp (θ * |x|) := fun x => by
    have e : PG (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) (normSq v / m) g x = Sc.Pop (-(1 / ((r : ℝ) - 1))) s g x := by
      unfold PG Sc.Pop; simp only [neg_mul]; rfl
    have := resid (b := r - 1) A0 (by linarith) θ1 (σ2.trans (Q1.trans Dm)) ((mul_le_mul_of_nonneg_left s2 (sq_nonneg θ)).trans θQ) μ1 hk.le (res θ θ1 x)
    rw [hΨ]; simp only [e]
    refine this.trans ?_
    gcongr; linarith
  have M1 := c.Mfam_small hη hL hLm' D0 hv hQ (E := 5 * r * A * Real.exp (-(θ * μ))) (by positivity) rho
  rw [Mfam_sub, Mfam_sub, Mfam_one] at M1
  -- the pairing with `T - F(X_T)`
  set W := fun σ => (cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ) with hW
  have Wb : ∀ σ, |W σ| ≤ 2 * r ^ 2 * L := fun σ => by
    have h1 := cutoff_abs_clip (m := m) (d := d) (K := K) (F := F) r1 L σ
    have h2 := partner_abs (m := m) (d := d) (K := K) (F := F) r1 L (atCut r m d K L F σ)
    have h3 := abs_sub (cutoff r m d K L F σ : ℝ) (partnerMean r m d K L F (atCut r m d K L F σ))
    have h4 : ((r : ℝ) - 1) * L + L + (r - 1) * ((r - 1) * L + L) = r ^ 2 * L := by ring
    have : 0 ≤ (r : ℝ) ^ 2 * L := by positivity
    simp only [hW]; linarith
  have pair : |avg n m (fun σ => W σ * g (lin v (atCut r m d K L F σ) / P))| ≤
      A * (μ ^ 2 + D ^ 2 / m) * avg n m (fun σ => |W σ|) + 2 * r ^ 2 * L * (A * Real.exp (-(θ * μ))) * (2000 * r * L) := by
    refine (avg_abs _).trans ?_
    have ex := c.score_cut hη hL hLm' D0 hv hQ
    calc _ ≤ avg n m fun σ => A * (μ ^ 2 + D ^ 2 / m) * |W σ| + 2 * r ^ 2 * L * (A * Real.exp (-(θ * μ))) * Real.exp (|lin v (atCut r m d K L F σ)| / D) := avg_mono fun σ _ => ?_
      _ = A * (μ ^ 2 + D ^ 2 / m) * avg n m (fun σ => |W σ|) + 2 * r ^ 2 * L * (A * Real.exp (-(θ * μ))) * avg n m (fun σ => Real.exp (|lin v (atCut r m d K L F σ)| / D)) := by
          rw [avg_add, avg_mul, avg_mul]
      _ ≤ _ := by gcongr
    have k1 := near_off (μ := μ) A0 θ1 (σ2.trans Q1) (sm.bd _) (gb (lin v (atCut r m d K L F σ) / P))
    have e : θ * |lin v (atCut r m d K L F σ) / P| = |lin v (atCut r m d K L F σ)| / D := by rw [abs_div, abs_of_pos P0, hθ]; field_simp
    rw [e] at k1
    rw [abs_mul]
    have w0 := abs_nonneg (W σ)
    have y0 : 0 ≤ A * (Real.exp (-(θ * μ)) * Real.exp (|lin v (atCut r m d K L F σ)| / D)) := by positivity
    have k2 := mul_le_mul_of_nonneg_left k1 w0
    have k3 := mul_le_mul_of_nonneg_right (Wb σ) y0
    linarith
  -- the sum
  set EW := avg n m fun σ => |W σ| with hEW
  have EW0 : 0 ≤ EW := avg_nonneg fun _ _ => abs_nonneg _
  set Y := Real.exp (-(θ * μ)) with hY
  have Y0 : 0 < Y := Real.exp_pos _
  set e1 := D ^ 2 * (α / m + (12 * h + 24 * r * L / m) / P) with he1
  have hh := c.hh
  have e10 : 0 ≤ e1 := by positivity
  have r5 : (r : ℝ) ^ 3 ≤ r ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have r2 : (r : ℝ) ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have r55 : (1 : ℝ) ≤ r ^ 5 := one_le_pow₀ (by linarith)
  have t1 : |Mfam r m d K L F (fun x => v x / P) (Sc.phi (lam r n m)) - avg n m fun σ => (cutoff r m d K L F σ : ℝ)| ≤
      2 ^ 20 * r ^ 5 * A * e1 + (A * (μ ^ 2 + D ^ 2 / m) * EW + 2 * r ^ 2 * L * (A * Y) * (2000 * r * L)) + 1000 * r * L * (5 * r * A * Y) := by
    have a' : 2 ^ 20 * r ^ 5 * A * D ^ 2 * (α / m + (12 * h + 24 * r * L / m) / P) = 2 ^ 20 * r ^ 5 * A * e1 := by rw [he1]; ring
    rw [a'] at a
    have x1 := abs_le.1 a; have x2 := abs_le.1 pair; have x3 := abs_le.1 M1
    exact abs_le.2 ⟨by linarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2], by linarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2]⟩
  refine t1.trans ?_
  have u1 : 1000 * r * L * (5 * r * A * Y) ≤ 5000 * r ^ 5 * A * ((L : ℝ) ^ 2 * Y) := by
    calc _ = 5000 * r ^ 2 * A * (L * 1 * Y) := by ring
      _ ≤ 5000 * r ^ 5 * A * (L * L * Y) := by gcongr
      _ = _ := by ring
  have u2 : 2 * r ^ 2 * L * (A * Y) * (2000 * r * L) ≤ 4000 * r ^ 5 * A * ((L : ℝ) ^ 2 * Y) := by
    calc _ = 4000 * r ^ 3 * A * ((L : ℝ) ^ 2 * Y) := by ring
      _ ≤ _ := by gcongr
  have u3 : A * (μ ^ 2 + D ^ 2 / m) * EW ≤ r ^ 5 * A * ((μ ^ 2 + D ^ 2 / m) * EW) := by
    calc _ = 1 * A * ((μ ^ 2 + D ^ 2 / m) * EW) := by ring
      _ ≤ _ := by gcongr
  have z1 : 0 ≤ r ^ 5 * A * e1 := by positivity
  have z2 : 0 ≤ r ^ 5 * A * ((μ ^ 2 + D ^ 2 / m) * EW) := by positivity
  have z3 : 0 ≤ r ^ 5 * A * ((L : ℝ) ^ 2 * Y) := by positivity
  have fin : 2 ^ 21 * r ^ 5 * A * (e1 + (μ ^ 2 + D ^ 2 / m) * EW + (L : ℝ) ^ 2 * Y) = 2 ^ 21 * (r ^ 5 * A * e1) + 2 ^ 21 * (r ^ 5 * A * ((μ ^ 2 + D ^ 2 / m) * EW)) + 2 ^ 21 * (r ^ 5 * A * ((L : ℝ) ^ 2 * Y)) := by ring
  rw [fin]; linarith

end Last
