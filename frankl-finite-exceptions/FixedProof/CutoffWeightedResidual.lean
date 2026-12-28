module

public import FixedProof.CutoffResidualCharge
public import FixedProof.ResidualDefectAverage
public import FixedProof.CutoffMovingWindow
public import FixedProof.LongClipOffset
public import FixedProof.ResidualExceptional

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1700000 in
/-- The finite R62 average. A bounded original defect pays for the
crossed layers, the moving window pays for local score variation, and
the exceptional term is controlled separately by its probability. -/
theorem cutoff_weighted_residual {r n m t u d K L : ℕ} {h η C₁ D C A M : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L)
    (small : h * √(m : ℝ) ≤ 1)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r))
    (cubic : (((r - 1) * L : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (expRate : 6 * (r : ℝ) + (4 * (r : ℝ) + 500 * r ^ 2) ≤ C₁)
    (C₁one : 1 ≤ C₁) (hD : 0 ≤ D) (hC : 0 < C) {a : Fin n → ℝ} (total : ∑ i, a i = 0) :
    let B := (r - 1) * L
    let P := √(m : ℝ)
    let c := normalizedScore m a
    let Δ := lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)
    let ℓ := (d : ℝ) * (m / n : ℝ) - K
    let γ := (1 / 4) * weight n d m K *
      Real.exp (-(500 * (r : ℝ) ^ 2 + lam r n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)))
    1 ≤ P → 1 / 2 ≤ Δ * P → 0 ≤ ℓ → ℓ ^ 2 ≤ 2 * P →
    Centred m c → normSq c ≤ C ^ 2 * m →
    Locate.E d (Locate.famD F a) ≤ A * γ → 0 ≤ A →
    ∀ (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
    let f := Test.scoreClip r m d K L D c F cut.shifted cross
    let Z := fun σ => lin c (chain m d σ K)
    let W := fun σ => Curved.weight (lam r n m) (Z σ / P) * Real.exp (-C₁ * |Z σ / P|)
    let good := fun σ => |Z σ| ≤ (L : ℝ) ∧ |(f.cut σ : ℝ) - Z σ| ≤ P
    ∀ (E : ℝ),
    avg n m (fun σ => |(f.cut σ : ℝ)| ^ 4) ≤ M * P ^ 8 →
    avg n m (fun σ => |Z σ| ^ 4) ≤ M * P ^ 8 →
    avg n m (fun σ => ii (¬ good σ)) ≤ E / P ^ 8 →
    16 * M * E ≤ P ^ 2 →
    avg n m (fun σ => W σ * ((f.cut σ : ℝ) - Z σ) ^ 2) ≤
      (161 + 48 * (4096 * C ^ 2) + 8 * A) * P := by
  intro B P c Δ ℓ γ P1 scale ell ell2 cent cnorm defRatio A0 cross f Z W good E momT momZ prob smallE
  have P0 : 0 < P := cut.P0
  have Δ0 : 0 < Δ := pos_of_mul_pos_left (by linarith only [scale]) P0.le
  have γ0 : 0 < γ := by dsimp [γ]; have := cut.W0; positivity
  have eqP : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  obtain ⟨U, u0, variation, mean⟩ := cutoff_moving_window cut frame fit C₁one cent
  have w0 (σ : Equiv.Perm (Fin n)) : 0 ≤ W σ := by dsimp [W, Curved.weight]; positivity
  have w1 (σ : Equiv.Perm (Fin n)) : W σ ≤ 1 := by
    have h₁ : Curved.weight (lam r n m) (Z σ / P) ≤ 1 := Real.exp_le_one_iff.mpr
      (by have := mul_nonneg cut.lam_pos.le (sq_nonneg (Z σ / P)); linarith)
    have h₂ : Real.exp (-C₁ * |Z σ / P|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    simpa only [one_mul] using mul_le_mul h₁ h₂ (Real.exp_pos _).le zero_le_one
  have bw : avg n m (fun σ => W σ * U σ ^ 2) ≤ (4096 * C ^ 2) * P := by
    calc
      _ ≤ 4096 * normSq c / P := mean
      _ ≤ 4096 * (C ^ 2 * m) / P := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left cnorm (by norm_num)) P0.le
      _ = _ := by rw [← eqP]; field_simp [P0.ne'] <;> ring
  let V := fun σ => W σ * (16 + 4 * (2 * (U σ + ℓ + 1)) ^ 2)
  have V0 (σ : Equiv.Perm (Fin n)) : 0 ≤ V σ := mul_nonneg (w0 _) (by positivity)
  have vAvg : avg n m V ≤ (160 + 48 * (4096 * C ^ 2)) * P := by
    have pts (σ : Equiv.Perm (Fin n)) (_ : σ ∈ sides n m) :
        V σ ≤ (64 + 48 * ℓ ^ 2) + 48 * (W σ * U σ ^ 2) := by
      have sq : (U σ + ℓ + 1) ^ 2 ≤ 3 * (U σ ^ 2 + ℓ ^ 2 + 1) := by
        nlinarith only [sq_nonneg (U σ - ℓ), sq_nonneg (U σ - 1), sq_nonneg (ℓ - 1)]
      dsimp only [V]
      have h := mul_le_mul_of_nonneg_left sq (w0 σ)
      have ww := mul_le_mul_of_nonneg_right (w1 σ) (show 0 ≤ 64 + 48 * ℓ ^ 2 by positivity)
      nlinarith only [h, ww]
    have h := avg_mono pts
    rw [avg_add, avg_const, avg_mul] at h
    exact h.trans (by nlinarith only [bw, ell2, P1])
  have Bfit : B ≤ K ∧ K + L ≤ d := by
    have a : (r + 2) * (B + r) ≤ K := frame.hK
    have b : (r + 2) * (B + r) + (u + t - 1) + K ≤ d := frame.he
    have c := Nat.mul_le_mul_right (B + r) (show 1 ≤ r + 2 by omega)
    have e := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by have := cut.hr; omega)
    have e' : L ≤ B := by simpa [B] using e
    omega
  let diff := fun σ => W σ * ((f.cut σ : ℝ) - Z σ) ^ 2
  have localBound (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) (hq : good σ) :
      diff σ ≤ V σ + 8 * (P / γ) * ∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ),
        weight n d m (rank K j) * Locate.famD F a (chain m d σ (rank K j)) := by
    have hZ := abs_le.mp hq.1
    have Lb : (L : ℝ) ≤ B := by
      have e := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by have := cut.hr; omega)
      exact_mod_cast (show L ≤ B by simpa [B] using e)
    have lo : -(B : ℝ) ≤ Z σ := by linarith only [hZ.1, Lb]
    have er : lam r n m + (4 * (r : ℝ) + 500 * r ^ 2) ≤ C₁ := by linarith only [expRate, cut.lam_le]
    have pt := score_clip_residual_charge cut frame small fit cubic (a := a) (c := c) cross
      (show 0 ≤ C₁ by linarith) hD Δ0 ell (u0 σ) scale er σ hσ lo hZ.2 hq.2
      (fun j hj hin => ⟨variation σ hσ j hj hin, long_clip_offset cut frame total Δ0 σ hσ j hj⟩)
    simpa only [diff, sq_abs] using pt
  have def0 (X : Finset (Fin n)) : 0 ≤ Locate.famD F a X := (Locate.famD_mem F a X).1
  have dAvg := residual_average_of_charge cut.hdm Bfit.1 Bfit.2 _ def0 good diff V V0
    (C := 8 * (P / γ)) (by positivity) localBound
  have exc := bad_residual_le_scale (fun σ => (f.cut σ : ℝ)) Z W good w0 w1 P0 momT momZ prob smallE
  have expense : 8 * (P / γ) * Locate.E d (Locate.famD F a) ≤ 8 * A * P := by
    refine (mul_le_mul_of_nonneg_left defRatio (by positivity : 0 ≤ 8 * (P / γ))).trans_eq ?_
    field_simp [γ0.ne'] <;> ring
  have exc' : avg n m (fun σ => if good σ then 0 else diff σ) ≤ P := by
    refine (avg_congr fun σ _ => ?_).le.trans exc
    by_cases b : good σ <;> simp [b, diff]
  exact dAvg.trans ((add_le_add (add_le_add vAvg expense) exc').trans_eq (by ring))

end Last
