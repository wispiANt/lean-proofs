module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Joined.WindowHomogeneous.RowTail

@[expose] public section

/-! The mean cutoff of a row test, and its value for a smooth step: `ET_g = -M/2+o(τ)`
(16.1 and the first half of 16.2, without boxes and without Fourier inversion). -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ}

/-- `ET = -R+∫_{-R}^R E_s f ds`, §12 (Cutoffs), for the row law with `d/10` pairs. -/
noncomputable def cutoffMean (d m : ℕ) (v : Fin N → ℝ) (R : ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  -R+∫ s in -R..R, rowMean d m v (rowRate d) s f

variable [NeZero d]

theorem rowMean_continuous (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) :
    Continuous fun s => rowMean d m v (rowRate d) s f := by
  have h : (fun s => rowMean d m v (rowRate d) s f) = fun s =>
      ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      ((∑ p : RowPos d m ≃ Fin N, (∏ i ∈ range n.val, (1+-s*d/rowRate d*
        (v (p (slotL d m i))-v (p (slotR d m i)))))*f (referencePool p))/
        Fintype.card (RowPos d m ≃ Fin N)) := by
    funext s; exact rowMean_repr v _ s rowRate_floor.le f
  rw [h]
  fun_prop

/-- The scores and the window for one row. -/
structure RowWindow (d N : ℕ) (τ R : ℝ) : Prop where
  one : 1 ≤ R
  tilt : 160*(R*τ) ≤ 1
  size : 100*R^2 ≤ d

theorem RowWindow.use {τ R s : ℝ} (h : RowWindow d N τ R) (hτ : 0 ≤ τ) (hs : |s| ≤ R) :
    160*(|s| *τ) ≤ 1 ∧ 10*s^2 ≤ d ∧ 8*(|-s*d/rowRate d| *τ) ≤ 1 ∧
      16*(|-s*d/rowRate d| *τ) ≤ 1 := by
  have h₁ := mul_le_mul_of_nonneg_right hs hτ
  have h₂ : s^2 ≤ R^2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have := h.tilt; have := h.size
  have h₃ : 0 ≤ |s| *τ := mul_nonneg (abs_nonneg _) hτ
  rw [rowRate_drift]
  refine ⟨by linarith,by nlinarith,by nlinarith,by nlinarith⟩

variable {v : Fin N → ℝ} {τ R : ℝ}

/-- One-sided localized masses decay: `E_s1{V ≥ -4} ≤ e^{50-s}`. -/
theorem above_mass (h : RowScores d m N v τ) (hw : RowWindow d N τ R) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ R) : rowMean d m v (rowRate d) s (fun U => above 4 (∑ i ∈ U, v i)) ≤
      Real.exp 50*Real.exp (-s) := by
  obtain ⟨h₁,h₂,-,-⟩ := hw.use h.pos.le (by rwa [abs_of_nonneg hs₀])
  have := hw.size; have := hw.one
  refine (rowMean_le_exp h h₁ h₂ (θ := 1) (A := Real.exp 4) (by have := h.small; have := hw.tilt; rw [abs_one]; nlinarith [h.pos])
    (by rw [one_mul,abs_of_nonneg hs₀]; nlinarith) (Real.exp_pos _).le fun U => ?_).trans ?_
  · unfold above
    split_ifs with h₃
    · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    · positivity
  · have h₃ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc _ ≤ Real.exp 1*Real.exp 4*Real.exp (36*1^2-1*s) := by gcongr
      _ = Real.exp (41-s) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (50-s) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [← Real.exp_add]; congr 1

theorem below_mass (h : RowScores d m N v τ) (hw : RowWindow d N τ R) {s : ℝ} (hs₀ : s ≤ 0)
    (hs : -R ≤ s) : rowMean d m v (rowRate d) s (fun U => below 4 (∑ i ∈ U, v i)) ≤
      Real.exp 50*Real.exp s := by
  obtain ⟨h₁,h₂,-,-⟩ := hw.use h.pos.le (s := s) (by rw [abs_of_nonpos hs₀]; linarith)
  have := hw.size; have := hw.one
  refine (rowMean_le_exp h h₁ h₂ (θ := -1) (A := Real.exp 4) (by have := h.small; have := hw.tilt; rw [abs_neg,abs_one]; nlinarith [h.pos])
    (by rw [neg_one_mul,abs_neg,abs_of_nonpos hs₀]; nlinarith) (Real.exp_pos _).le
    fun U => ?_).trans ?_
  · unfold below
    split_ifs with h₃
    · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    · positivity
  · have h₃ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc _ ≤ Real.exp 1*Real.exp 4*Real.exp (36*(-1)^2-(-1)*s) := by gcongr
      _ = Real.exp (41+s) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (50+s) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [← Real.exp_add]

/-- The rate of the errors of `rowMean_step`. -/
noncomputable def stepErr (d N : ℕ) (τ : ℝ) : ℝ :=
  Real.exp 60*(d/N*τ+τ^2+1/d)

theorem integral_combo {f g k : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hk : Continuous k) (κ a b : ℝ) : ∫ s in a..b, (f s+(g s+κ*k s)) =
      (∫ s in a..b, f s)+((∫ s in a..b, g s)+κ*∫ s in a..b, k s) := by
  have h₁ := intervalIntegral.integral_add (μ := volume) (hf.intervalIntegrable a b)
    ((hg.add (hk.const_mul κ)).intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_add (μ := volume) (hg.intervalIntegrable a b)
    ((hk.const_mul κ).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at h₂
  rw [← h₂]; exact h₁

/-- `E_a φ-E_b φ` for a localized `φ` over a one-sided window. -/
theorem window_increment {φ ψ₀ ψ₁ χ₁ χ₂ χ₃ : ℝ → ℝ} {B a b ρ : ℝ} (h : RowScores d m N v τ)
    (hw : RowWindow d N τ R) (hB : 0 ≤ B) (hL : Local φ ψ₀ ψ₁ χ₁ χ₂ B τ) (hχ : ∀ u, χ₁ u ≤ 1)
    (hχ₃ : ∀ u u', |u'-u| ≤ τ → χ₂ u ≤ χ₃ u') (hab : a ≤ b) (ha : -R ≤ a) (hb : b ≤ R)
    (E : ℝ → ℝ) (hE : Continuous E)
    (hm : ∀ s ∈ Set.Icc a b, rowMean d m v (rowRate d) s (fun U => χ₃ (∑ i ∈ U, v i)) ≤ E s)
    (hρ : ∫ s in a..b, (54*d/N*(160*|s|+6)*τ+14*(τ^2+1/d))*E s+
      8*d*τ^2*Real.exp (-rowRate d/6) ≤ ρ) :
    |(∫ s in a..b, rowMean d m v (rowRate d) s (fun U => ψ₀ (∑ i ∈ U, v i)))+
        d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))*
          (∫ s in a..b, rowMean d m v (rowRate d) s (fun U => ψ₁ (∑ i ∈ U, v i)))-
        (rowMean d m v (rowRate d) a (fun U => φ (∑ i ∈ U, v i))-
          rowMean d m v (rowRate d) b (fun U => φ (∑ i ∈ U, v i)))| ≤ B*ρ := by
  have := h.nonempty
  have hN : 1 < N := by have := h.card; have := h.large; omega
  set κ := d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))
  let u' := fun s : ℝ => -(d*∑ n ∈ range ⌊rowRate d+rowRate d⌋₊, poissonMass (rowRate d) n*
    freshMean d m v (-s*d/rowRate d) φ n)
  have hd (s : ℝ) := rowMean_hasDerivAt (m := m) v (rowRate d) (rowRate_pos (d := d)) (rowRate_floor (d := d)) φ s
  have hc : Continuous u' := by
    unfold u' freshMean arrMean pairWeight; fun_prop
  have c₀ := rowMean_continuous (d := d) (m := m) v (fun U => ψ₀ (∑ i ∈ U, v i))
  have c₁ := rowMean_continuous (d := d) (m := m) v (fun U => ψ₁ (∑ i ∈ U, v i))
  have h₁ : ∫ s in a..b, u' s = rowMean d m v (rowRate d) b (fun U => φ (∑ i ∈ U, v i))-
      rowMean d m v (rowRate d) a (fun U => φ (∑ i ∈ U, v i)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)
  have h₂ : (∫ s in a..b, rowMean d m v (rowRate d) s (fun U => ψ₀ (∑ i ∈ U, v i)))+
        κ*(∫ s in a..b, rowMean d m v (rowRate d) s (fun U => ψ₁ (∑ i ∈ U, v i)))-
        (rowMean d m v (rowRate d) a (fun U => φ (∑ i ∈ U, v i))-
          rowMean d m v (rowRate d) b (fun U => φ (∑ i ∈ U, v i))) =
      ∫ s in a..b, (u' s+(rowMean d m v (rowRate d) s (fun U => ψ₀ (∑ i ∈ U, v i))+
        κ*rowMean d m v (rowRate d) s (fun U => ψ₁ (∑ i ∈ U, v i)))) := by
    rw [integral_combo hc c₀ c₁ κ a b,h₁]; ring
  rw [h₂]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hρ hB)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  have hsR : |s| ≤ R := abs_le.mpr ⟨ha.trans hs.1,hs.2.trans hb⟩
  obtain ⟨-,-,-,h₃⟩ := hw.use h.pos.le hsR
  have h₄ := rowMean_step (m := m) (l := rowRate d) (s := s) h.bd (by linarith [h.small,h.pos]) hN rowRate_pos
    rowRate_floor h₃ h.sum h.norm hB hL hχ hχ₃
  rw [rowRate_drift] at h₄
  refine h₄.trans ?_
  have hτ := h.pos
  have h₅ : 0 ≤ 54*(d:ℝ)/N*(160*|s|+6)*τ+14*(τ^2+1/d) := by positivity
  have h₆ := mul_le_mul_of_nonneg_left (hm s hs) (mul_nonneg hB h₅)
  have h₇ : 16*(10*|s|) = 160*|s| := by ring
  rw [h₇]
  linarith

/-- The integrand of the errors against `e^{-|s|/2}`. -/
theorem err_pointwise (hd : 6 ≤ d) (hτ : 0 ≤ τ) (hw : RowWindow d N τ R) {s : ℝ}
    (hs : |s| ≤ R) :
    (54*d/N*(160*|s|+6)*τ+14*(τ^2+1/d))*(Real.exp 50*Real.exp (-|s|))+
        8*d*τ^2*Real.exp (-rowRate d/6) ≤ 1/2*stepErr d N τ*Real.exp (-|s|/2) := by
  have hd₀ : (6:ℝ) ≤ d := by exact_mod_cast hd
  set x := |s| with hx
  have hx₀ : 0 ≤ x := abs_nonneg s
  set e := Real.exp (-x/2) with he
  have he₀ : 0 < e := Real.exp_pos _
  have he₁ : Real.exp (-x) = e*e := by rw [← Real.exp_add]; congr 1; ring
  have h₁ : x*e ≤ 1 := by
    have h₂ : x ≤ Real.exp (x/2) := by
      have h₃ := Real.add_one_le_exp (x/4)
      have h₄ : Real.exp (x/2) = Real.exp (x/4)*Real.exp (x/4) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h₄]; nlinarith [sq_nonneg (1-x/4)]
    have h₃ : Real.exp (x/2)*e = 1 := by rw [← Real.exp_add]; simp; ring
    nlinarith
  have h₂ : e ≤ 1 := by rw [he]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h₃ : (160*x+6)*Real.exp (-x) ≤ 166*e := by rw [he₁]; nlinarith
  have h₄ : Real.exp (-x) ≤ e := by rw [he₁]; nlinarith
  have h₅ : 8*d*τ^2*Real.exp (-rowRate d/6) ≤ 800*τ^2*e := by
    have hR := hw.size; have hR₁ := hw.one
    have h₆ : x ≤ d/100 := by nlinarith
    have h₇ : Real.exp (-rowRate d/6) ≤ Real.exp (-(d/100:ℝ))*e := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; unfold rowRate; linarith
    have h₈ : (d:ℝ)*Real.exp (-(d/100:ℝ)) ≤ 100 := by
      have h₉ := Real.add_one_le_exp (d/100:ℝ)
      rw [Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have h₉ : 0 ≤ 8*τ^2 := by positivity
    calc _ ≤ 8*d*τ^2*(Real.exp (-(d/100:ℝ))*e) :=
          mul_le_mul_of_nonneg_left h₇ (by positivity)
      _ = 8*τ^2*e*(d*Real.exp (-(d/100:ℝ))) := by ring
      _ ≤ 8*τ^2*e*100 := mul_le_mul_of_nonneg_left h₈ (by positivity)
      _ = _ := by ring
  have h₆ : (18000:ℝ)*Real.exp 50 ≤ Real.exp 60 := by
    have h₇ : (18000:ℝ) ≤ Real.exp 10 := by
      have h₈ : Real.exp 10 = Real.exp 1^10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h₈]
      have := pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_d9) 10
      refine le_trans ?_ this
      norm_num
    calc _ ≤ Real.exp 10*Real.exp 50 := mul_le_mul_of_nonneg_right h₇ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  have h₇ : (51:ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50:ℝ)]
  unfold stepErr
  set D : ℝ := d/N*τ
  have hD : 0 ≤ D := by positivity
  have hF : 0 ≤ τ^2+1/(d:ℝ) := by positivity
  set F := τ^2+1/(d:ℝ) with hFdef
  set E := Real.exp 50
  have hE : 0 < E := Real.exp_pos _
  have hF₂ : τ^2 ≤ F := by rw [hFdef]; have : 0 ≤ 1/(d:ℝ) := by positivity
                           linarith
  have h₈ : 54*(d:ℝ)/N*(160*x+6)*τ = 54*D*(160*x+6) := by simp only [D]; ring
  have h₉ : d/N*τ+τ^2+1/(d:ℝ) = D+F := by rw [hFdef]; ring
  rw [h₈,h₉]
  have b₁ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 54*D*E)
  have b₂ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 14*F*E)
  have b₃ : 800*τ^2*e ≤ 16*E*F*e := by
    have : 800*τ^2 ≤ 16*E*F := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀.le
  have b₄ := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ (D+F)*e)
  have b₅ : 0 ≤ D*E*e := by positivity
  have b₆ : 0 ≤ F*E*e := by positivity
  nlinarith

theorem integral_exp_half {R : ℝ} : ∫ s in (0:ℝ)..R, Real.exp (-s/2) ≤ 2 := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => -2*Real.exp (-s/2)) (Real.exp (-s/2)) s := by
    have := (((hasDerivAt_id s).neg.div_const 2).exp).const_mul (-2)
    refine this.congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := Real.exp_pos (-R/2)
  simp; linarith

theorem stepErr_nonneg (hτ : 0 ≤ τ) : 0 ≤ stepErr d N τ := by unfold stepErr; positivity

/-- The two one-sided forms. -/
theorem increment_above {φ ψ₀ ψ₁ : ℝ → ℝ} {B : ℝ} (h : RowScores d m N v τ)
    (hw : RowWindow d N τ R) (hL : Smooth φ ψ₀ ψ₁ B)
    (hz : ∀ x, x ≤ -1 → φ x = 0 ∧ ψ₀ x = 0 ∧ ψ₁ x = 0) :
    |(∫ s in (0:ℝ)..R, rowMean d m v (rowRate d) s (fun U => ψ₀ (∑ i ∈ U, v i)))+
        d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))*
          (∫ s in (0:ℝ)..R, rowMean d m v (rowRate d) s (fun U => ψ₁ (∑ i ∈ U, v i)))-
        (rowMean d m v (rowRate d) 0 (fun U => φ (∑ i ∈ U, v i))-
          rowMean d m v (rowRate d) R (fun U => φ (∑ i ∈ U, v i)))| ≤ B*stepErr d N τ := by
  have hR := hw.one
  refine window_increment h hw hL.nonneg (hL.local_above h.pos.le h.small hz)
    (fun u => by unfold above; split_ifs <;> norm_num) (χ₃ := above 4) (fun u u' hu => ?_)
    (by linarith) (by linarith) le_rfl (fun s => Real.exp 50*Real.exp (-|s|)) (by fun_prop)
    (fun s hs => ?_) ?_
  · have := (abs_le.mp hu).1; have := h.small
    unfold above; split_ifs <;> linarith
  · rw [abs_of_nonneg hs.1]; exact above_mass h hw hs.1 hs.2
  · calc _ ≤ ∫ s in (0:ℝ)..R, 1/2*stepErr d N τ*Real.exp (-s/2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          have := err_pointwise (N := N) h.large h.pos.le hw (s := s)
            (by rw [abs_of_nonneg hs.1]; exact hs.2)
          rw [abs_of_nonneg hs.1] at this ⊢; exact this
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          nlinarith [integral_exp_half (R := R),stepErr_nonneg (d := d) (N := N) h.pos.le]

theorem increment_below {φ ψ₀ ψ₁ : ℝ → ℝ} {B : ℝ} (h : RowScores d m N v τ)
    (hw : RowWindow d N τ R) (hL : Smooth φ ψ₀ ψ₁ B)
    (hz : ∀ x, 1 ≤ x → φ x = 0 ∧ ψ₀ x = 0 ∧ ψ₁ x = 0) :
    |(∫ s in (-R)..0, rowMean d m v (rowRate d) s (fun U => ψ₀ (∑ i ∈ U, v i)))+
        d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))*
          (∫ s in (-R)..0, rowMean d m v (rowRate d) s (fun U => ψ₁ (∑ i ∈ U, v i)))-
        (rowMean d m v (rowRate d) (-R) (fun U => φ (∑ i ∈ U, v i))-
          rowMean d m v (rowRate d) 0 (fun U => φ (∑ i ∈ U, v i)))| ≤ B*stepErr d N τ := by
  have hR := hw.one
  refine window_increment h hw hL.nonneg (hL.local_below h.pos.le h.small hz)
    (fun u => by unfold below; split_ifs <;> norm_num) (χ₃ := below 4) (fun u u' hu => ?_)
    (by linarith) le_rfl (by linarith) (fun s => Real.exp 50*Real.exp (-|s|)) (by fun_prop)
    (fun s hs => ?_) ?_
  · have := (abs_le.mp hu).2; have := h.small
    unfold below; split_ifs <;> linarith
  · rw [abs_of_nonpos hs.2,neg_neg]; exact below_mass h hw hs.2 hs.1
  · calc _ ≤ ∫ s in (-R)..0, 1/2*stepErr d N τ*Real.exp (-(-s)/2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          have := err_pointwise (N := N) h.large h.pos.le hw (s := s)
            (by rw [abs_of_nonpos hs.2]; linarith [hs.1])
          rw [abs_of_nonpos hs.2] at this ⊢; exact this
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          have he := intervalIntegral.integral_comp_neg (a := -R) (b := 0)
            (fun s : ℝ => Real.exp (-s/2))
          rw [he,neg_zero,neg_neg]
          nlinarith [integral_exp_half (R := R),stepErr_nonneg (d := d) (N := N) h.pos.le]

end WindowHomogeneous
