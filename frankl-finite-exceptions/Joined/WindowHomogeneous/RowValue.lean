module

public import Joined.WindowHomogeneous.SmoothCutoff
public import Joined.WindowHomogeneous.StepExists
public import Joined.WindowHomogeneous.WindowIntegral

@[expose] public section

/-! (16.1) for one row: `ET = c_σ(Ef-1/2)-M/3+O(δ𝖣₀)+o(τ)`. -/

namespace WindowHomogeneous

open Finset WindowMerge Filter MeasureTheory
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d]

/-- `H(V)` for the row. -/
noncomputable def rowHalf (v : Fin N → ℝ) (U : Finset (Fin N)) : ℝ :=
  if 0 ≤ ∑ i ∈ U, v i then 1 else 0

/-- A primitive of a tent of width `κ`. -/
noncomputable def tent (κ x : ℝ) : ℝ := max 0 (min 1 (2-|x|/κ))

theorem tent_facts {κ : ℝ} (hκ : 0 < κ) : Continuous (tent κ) ∧
    (∀ x, 0 ≤ tent κ x ∧ tent κ x ≤ 1) ∧ (∀ x, |x| ≤ κ → tent κ x = 1) ∧
    (∀ x, 2*κ ≤ |x| → tent κ x = 0) ∧ ∀ x y, |tent κ x-tent κ y| ≤ 1/κ*|x-y| := by
  refine ⟨by unfold tent; fun_prop,fun x => ⟨le_max_left _ _,max_le (by norm_num)
    (min_le_left _ _)⟩,fun x hx => ?_,fun x hx => ?_,fun x y => ?_⟩
  · have : |x|/κ ≤ 1 := by rwa [div_le_one hκ]
    unfold tent; rw [min_eq_left (by linarith)]; norm_num
  · have : 2 ≤ |x|/κ := by rwa [le_div_iff₀ hκ]
    unfold tent; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
  · unfold tent
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
    have : (2-|x|/κ)-(2-|y|/κ) = -(1/κ*(|x|-|y|)) := by ring
    rw [this,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1/κ),sub_self,abs_zero]
    exact max_le (by positivity)
      (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by positivity))

theorem abs_mean {v : Fin N → ℝ} {τ : ℝ} (h : RowScores d m N v τ) (hd : 60 ≤ d)
    (hτ : 16*τ ≤ 1) : uniMean d m v (fun x => |x|) ≤ 4*Real.exp 36 := by
  have := h.nonempty
  have hd' : (60:ℝ) ≤ d := by exact_mod_cast hd
  have hl := rowRate_floor (d := d) |>.le
  have e₁ := rowMean_exp (m := m) h (s := 0) (θ := 1) (by simp) (by simp)
    (by simpa using hτ) (by simp)
  have e₂ := rowMean_exp (m := m) h (s := 0) (θ := -1) (by simp) (by simp)
    (by simpa using hτ) (by simp)
  rw [setMean_zero] at e₁ e₂
  rw [← setMean_score]
  refine (setMean_mono (G := fun U => Real.exp (1*((∑ i ∈ U, v i)+0))+
    Real.exp (-1*((∑ i ∈ U, v i)+0))) fun U => ?_).trans ?_
  · set x := ∑ i ∈ U, v i
    have := Real.add_one_le_exp (1*(x+0)); have := Real.add_one_le_exp (-1*(x+0))
    have := Real.exp_pos (1*(x+0)); have := Real.exp_pos (-1*(x+0))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [setMean_add]
    have e : Real.exp (36*1^2) = Real.exp 36 := by norm_num
    have e' : Real.exp (36*(-1)^2) = Real.exp 36 := by norm_num
    rw [e] at e₁; rw [e'] at e₂; linarith

/-- `P(|V| ≤ κσ) ≤ Cκ+C_κ(1/r+τ+1/(dτ))`. -/
theorem near_mass {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {v : Fin N → ℝ} {τ : ℝ}
    (h : RowScores d m N v τ) (hd : 60 ≤ d) (hτ : 16*τ ≤ 1) :
    τ*setMean d m (fun U => if |(∑ i ∈ U, v i)/rowSigma d N| ≤ κ then 1 else 0) ≤
      16*Real.exp 36*κ*τ+4/κ*steinErr d N τ := by
  have := h.nonempty
  obtain ⟨tc,t₁,t₂,t₃,t₄⟩ := tent_facts hκ
  obtain ⟨r₁,r₂,-,-⟩ := rowSigma_facts h
  set ρ := rowSigma d N with hρ
  have hρ₀ : 0 < ρ := by linarith
  have hτ₀ := h.pos
  let φ := fun x => ∫ y in (0:ℝ)..x, tent κ y
  have hφ (x : ℝ) : HasDerivAt φ (tent κ x) x :=
    intervalIntegral.integral_hasDerivAt_right (tc.intervalIntegrable _ _)
      (tc.stronglyMeasurableAtFilter _ _) tc.continuousAt
  have hφb (x : ℝ) : |φ x| ≤ 2*κ := by
    have lip := fun (a b : ℝ) => convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) (C := 1) (fun z _ => (hφ z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs,abs_of_nonneg (t₁ z).1]; exact (t₁ z).2)
      (Set.mem_univ a) (Set.mem_univ b)
    have h₀ : φ 0 = 0 := by simp [φ]
    have near (y : ℝ) (hy : |y| ≤ 2*κ) : |φ y| ≤ 2*κ := by
      have := lip 0 y
      rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at this
      exact this.trans hy
    rcases le_total |x| (2*κ) with hx | hx
    · exact near x hx
    · rcases le_total 0 x with h₁ | h₁
      · rw [abs_of_nonneg h₁] at hx
        have e : φ x = φ (2*κ)+∫ y in (2*κ)..x, tent κ y :=
          (intervalIntegral.integral_add_adjacent_intervals (tc.intervalIntegrable _ _)
            (tc.intervalIntegrable _ _)).symm
        have e₂ : ∫ y in (2*κ)..x, tent κ y = ∫ _ in (2*κ)..x, (0:ℝ) :=
          intervalIntegral.integral_congr fun y hy => by
            rw [Set.uIcc_of_le hx] at hy
            exact t₃ y (hy.1.trans (le_abs_self y))
        rw [e,e₂]; simp only [intervalIntegral.integral_zero,add_zero]
        exact near _ (by rw [abs_of_pos (by linarith)])
      · rw [abs_of_nonpos h₁] at hx
        have e : φ x = φ (-(2*κ))+∫ y in (-(2*κ))..x, tent κ y :=
          (intervalIntegral.integral_add_adjacent_intervals (tc.intervalIntegrable _ _)
            (tc.intervalIntegrable _ _)).symm
        have e₂ : ∫ y in (-(2*κ))..x, tent κ y = ∫ _ in (-(2*κ))..x, (0:ℝ) :=
          intervalIntegral.integral_congr fun y hy => by
            rw [Set.uIcc_of_ge (by linarith)] at hy
            exact t₃ y ((by linarith [hy.2] : 2*κ ≤ -y).trans (neg_le_abs y))
        rw [e,e₂]; simp only [intervalIntegral.integral_zero,add_zero]
        exact near _ (by rw [abs_neg,abs_of_pos (by linarith)])
  have i₁ : 1 ≤ 1/κ := by rwa [le_div_iff₀ hκ,one_mul]
  have key := stein_unit_first (m := m) h hφ (B := 1/κ)
    (fun x => by rw [abs_of_nonneg (t₁ x).1]; exact (t₁ x).2.trans i₁) t₄
  rw [← hρ] at key
  set X := uniMean d m v (fun x => x/ρ*φ (x/ρ))
  set Y := uniMean d m v (fun x => tent κ (x/ρ))
  have hX : |X| ≤ 16*Real.exp 36*κ := by
    have e : |X| ≤ uniMean d m v (fun x => (4*κ)*|x|) := by
      simp only [X,uniMean_eq]
      refine abs_arrMean_le.trans (arrMean_mono fun p => ?_)
      rw [abs_mul,abs_div,abs_of_pos hρ₀]
      set y := rowScore v (rowSlots d m) p
      have q₁ : |y|/ρ ≤ 2*|y| := by
        rw [div_le_iff₀ hρ₀]; nlinarith [abs_nonneg y]
      exact (mul_le_mul q₁ (hφb _) (abs_nonneg _) (by positivity)).trans
        (le_of_eq (by ring))
    rw [uniMean_mul] at e
    have := mul_le_mul_of_nonneg_left (abs_mean h hd hτ) (by positivity : 0 ≤ 4*κ)
    linarith
  have hY : setMean d m (fun U => if |(∑ i ∈ U, v i)/ρ| ≤ κ then 1 else 0) ≤ Y := by
    simp only [Y]; rw [← setMean_score]
    refine setMean_mono fun U => ?_
    split_ifs with h₁
    · rw [t₂ _ h₁]
    · exact (t₁ _).1
  have h₂ : Y ≤ |X|+|X-Y| := by
    have := le_abs_self X; have := neg_le_abs (X-Y); linarith
  have h₃ := mul_le_mul_of_nonneg_left (hY.trans (h₂.trans (add_le_add_left hX _))) hτ₀.le
  have h₄ : 4*(1/κ)*steinErr d N τ = 4/κ*steinErr d N τ := by ring
  rw [h₄] at key
  rw [mul_add] at h₃
  linarith

end WindowHomogeneous
