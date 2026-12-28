module

public import Joined.WindowHomogeneous.Cutoff
public import Joined.WindowHomogeneous.FirstStep
public import Joined.WindowHomogeneous.PathTranslate

@[expose] public section

/-! `∫₀ᴿ E_sV₊ ds = ½E V₊²+O(τ)` for the row law. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

noncomputable def halfSq (u : ℝ) : ℝ := (max u 0)^2/2

theorem pos_local {τ : ℝ} (hτ : 0 ≤ τ) (hτ₁ : 8*τ ≤ 1) :
    First halfSq (fun u => max u 0) Real.exp (fun u => 2*Real.exp u) 3 τ := by
  have key {u : ℝ} (hu : -1 ≤ u) : 1 ≤ 3*Real.exp u := by
    have h₁ : Real.exp (-1) ≤ Real.exp u := Real.exp_le_exp.mpr hu
    have h₂ : (1:ℝ) ≤ 3*Real.exp (-1) := by
      have h₃ := Real.exp_one_lt_d9
      rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  refine ⟨fun u => (Real.exp_pos u).le,fun u u' hu => ?_,fun u => ?_,fun u u' hu => ?_,
    fun u x hx => ?_⟩
  · have h₁ := (abs_le.mp hu).2
    have h₂ : Real.exp (1/2) ≤ 2 := by
      have h₃ := Real.exp_one_lt_d9
      have h₄ : Real.exp (1/2)*Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1/2)]
    calc Real.exp u' ≤ Real.exp (1/2+u) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1/2)*Real.exp u := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  · have h₁ := Real.add_one_le_exp u
    have h₂ := Real.exp_pos u
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith)
  · by_cases h : -1 ≤ u
    · have h₁ : |max u' 0-max u 0| ≤ |u'-u| := abs_max_sub_max_le_abs u' u 0
      have h₂ := mul_le_mul_of_nonneg_left (key h) (abs_nonneg (u'-u))
      change |max u' 0-max u 0| ≤ _
      linarith
    · have h₁ := not_le.mp h
      have h₂ := (abs_le.mp hu).2
      change |max u' 0-max u 0| ≤ _
      rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_self,abs_zero]
      positivity
  · unfold halfSq
    by_cases h : -1 ≤ u
    · have h₂ := mul_le_mul_of_nonneg_left (key h) (sq_nonneg x)
      have h₃ : |(max (x+u) 0)^2/2-(max u 0)^2/2-x*max u 0| ≤ x^2 := by
        rw [abs_le]
        rcases le_total 0 u with h₄ | h₄ <;> rcases le_total 0 (x+u) with h₅ | h₅
        · rw [max_eq_left h₄,max_eq_left h₅]; constructor <;> nlinarith
        · rw [max_eq_left h₄,max_eq_right h₅]; constructor <;> nlinarith
        · rw [max_eq_right h₄,max_eq_left h₅]; constructor <;> nlinarith
        · rw [max_eq_right h₄,max_eq_right h₅]; constructor <;> nlinarith
      linarith
    · have h₁ := not_le.mp h
      have h₂ := (abs_le.mp hx).2
      rw [max_eq_right (by linarith),max_eq_right (by linarith)]
      norm_num; positivity

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

theorem score_abs (h : RowScores d m N v τ) (p : RowPos d m ≃ Fin N) :
    |rowScore v (rowSlots d m) p| ≤ d*τ := by
  unfold rowScore
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => h.bd _).trans ?_)
  rw [sum_const,card_rowSlots,nsmul_eq_mul]

theorem pos_step (h : RowScores d m N v τ) (hw : RowWindow d N τ R) (hτ : 120*τ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s ≤ R) :
    |-(d*∑ n ∈ range ⌊rowRate d+rowRate d⌋₊, poissonMass (rowRate d) n*
        freshMean d m v (-s*d/rowRate d) halfSq n)+
      rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0)| ≤
      τ*(1440*s+63)*(24*Real.exp (36-s))+75000*τ^2 := by
  have := h.nonempty
  have hN : 1 < N := by have := h.card; have := h.large; omega
  have hd₀ : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hτ₀ := h.pos
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hw.use hτ₀.le (by rwa [abs_of_nonneg hs₀])
  have hK := rowRate_floor (d := d)
  set l := rowRate d with hldef
  have hl : 0 < l := rowRate_pos
  set c := -s*d/l with hcdef
  have hcs : |c| = 10*s := by rw [hcdef,hldef,rowRate_drift,abs_of_nonneg hs₀]
  set Θ := 3*τ*(144*|c|+63) with hΘ
  have hΘ₀ : 0 ≤ Θ := by positivity
  have hΘ₁ : Θ ≤ 51 := by
    rw [hΘ,hcs]; rw [abs_of_nonneg hs₀] at k₁; linarith
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hwp (n : ℕ) (p : RowPos d m ≃ Fin N) : 0 < pairWeight v (slotL d m) (slotR d m) c n p :=
    pairWeight_pos h.bd k₃ p
  have step (n : ℕ) (hn : n < d) :
      |d*freshMean d m v c halfSq n-countMean d m v c n (fun u => max u 0)| ≤
        Θ*countMean d m v c n (fun u => 4*Real.exp u) := by
    have h₀ := fresh_first (Q := RowPos d m) (v := v) (c := c) (d := (d:ℝ)) (K := d) (n := n)
      row_slots hn (by rw [card_rowSlots]; omega)
      (by rw [card_rowSlots,Fintype.card_fin]; have := h.card; omega) h.bd k₄ hd₀
      (by rwa [Fintype.card_fin]) h.sum (by rw [Fintype.card_fin]; exact h.norm)
      (by norm_num) (pos_local hτ₀.le h.small)
    refine h₀.trans (mul_le_mul_of_nonneg_left (arrMean_mono fun p => ?_) hΘ₀)
    refine mul_le_mul_of_nonneg_left ?_ (hwp n p).le
    have h₁ : rowScore v (rowSlots d m) p = v (p (slotL d m n))+
        rowScore v ((rowSlots d m).erase (slotL d m n)) p :=
      (add_sum_erase _ (fun t => v (p t)) (row_slots.memα n hn)).symm
    change 2*Real.exp _ ≤ 4*Real.exp _
    rw [h₁,Real.exp_add]
    have h₂ : 1/2 ≤ Real.exp (v (p (slotL d m n))) := by
      have := Real.add_one_le_exp (v (p (slotL d m n)))
      linarith [(abs_le.mp (h.bd (p (slotL d m n)))).1,h.small]
    nlinarith [Real.exp_pos (rowScore v ((rowSlots d m).erase (slotL d m n)) p)]
  have cm (n : ℕ) (φ : ℝ → ℝ) {A : ℝ} (hn : n ≤ d) (hφ : ∀ u, |u| ≤ d*τ → |φ u| ≤ A) :
      |countMean d m v c n φ| ≤ A := by
    refine abs_arrMean_le.trans ?_
    have h₁ := countMean_one (m := m) v c hn
    calc _ ≤ arrMean (fun p : RowPos d m ≃ Fin N => A*
          (pairWeight v (slotL d m) (slotR d m) c n p*1)) := arrMean_mono fun p => by
          rw [abs_mul,abs_of_pos (hwp n p),mul_one,mul_comm A]
          exact mul_le_mul_of_nonneg_left (hφ _ (score_abs h p)) (hwp n p).le
      _ = A*countMean d m v c n (fun _ => 1) := arrMean_mul _ _
      _ = A := by rw [h₁,mul_one]
  have hsum : |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*(d*freshMean d m v c halfSq n))-
      rowMean d m v l s (fun U => max (∑ i ∈ U, v i) 0)| ≤
      Θ*rowMean d m v l s (fun U => 4*Real.exp (∑ i ∈ U, v i)) := by
    rw [rowMean_eq v l s hK.le (fun u => max u 0),rowMean_eq v l s hK.le (fun u => 4*Real.exp u),
      mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    have hr := reset_count_mass_nonneg l hl.le n
    rw [← mul_sub,abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (step n (by have := n.isLt; omega)) hr).trans
      (le_of_eq (by ring))
  have ht := truncation l hl.le (fun n => d*freshMean d m v c halfSq n)
    (A := 205*Real.exp (d*τ)) fun n hn => by
      have h₁ := step n (by omega)
      have h₂ := cm n (fun u => max u 0) (A := Real.exp (d*τ)) (by omega) fun u hu => by
        rw [abs_of_nonneg (le_max_right _ _)]
        have h₃ := (Real.add_one_le_exp u).trans (Real.exp_le_exp.mpr ((le_abs_self u).trans hu))
        exact max_le (by linarith) (Real.exp_pos _).le
      have h₃ := cm n (fun u => 4*Real.exp u) (A := 4*Real.exp (d*τ)) (by omega) fun u hu => by
        rw [abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self u).trans hu))
          (by norm_num)
      have h₄ := mul_le_mul hΘ₁ ((le_abs_self _).trans h₃)
        (arrMean_nonneg fun p => mul_nonneg (hwp n p).le (by positivity)) (by norm_num)
      have h₅ := abs_le.mp (h₁.trans h₄)
      have h₆ := abs_le.mp h₂
      rw [abs_le]; constructor <;> linarith
  have he : d*∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*freshMean d m v c halfSq n =
      ∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*(d*freshMean d m v c halfSq n) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hmass := rowMean_le_exp h k₁ k₂ (θ := 1) (A := 4)
    (f := fun U => 4*Real.exp (∑ i ∈ U, v i))
    (by rw [abs_one]; linarith) (by
      rw [one_mul,abs_of_nonneg hs₀]; have := hw.size; have := hw.one; nlinarith)
    (by norm_num) fun U => by rw [one_mul]
  have h₇ : Θ*rowMean d m v l s (fun U => 4*Real.exp (∑ i ∈ U, v i)) ≤
      τ*(1440*s+63)*(24*Real.exp (36-s)) := by
    refine (mul_le_mul_of_nonneg_left hmass hΘ₀).trans (le_of_eq ?_)
    rw [hΘ,hcs]; norm_num; ring
  have h₈ : 3/2*Real.exp (-l/6)*(205*Real.exp (d*τ)) ≤ 75000*τ^2 := by
    have h₁ : Real.exp (-l/6)*Real.exp (d*τ) ≤ Real.exp (-(d/120)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hτ hd₀.le
      rw [hldef]; unfold rowRate; linarith
    have h₂ : Real.exp (-(d/120)) ≤ 240*τ^2 := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((d:ℝ)/120)] :
        (d:ℝ)/120 ≤ Real.exp (d/120))).trans ?_
      rw [inv_div,div_le_iff₀ hd₀]
      have := h.inv_le; linarith
    calc _ = 615/2*(Real.exp (-l/6)*Real.exp (d*τ)) := by ring
      _ ≤ 615/2*(240*τ^2) := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)
      _ ≤ _ := by nlinarith [sq_nonneg τ]
  rw [he]
  have h₉ := abs_le.mp hsum
  have h₁₀ := abs_le.mp ht
  rw [abs_le]; constructor <;> linarith

/-- `|∫₀ᴿ E_sV₊ ds - ½E₀V₊²| ≤ Cτ` with an absolute constant. -/
theorem pos_integral (h : RowScores d m N v τ) (hw : RowWindow d N τ R) (hτ : 120*τ ≤ 1)
    (hR : 72 ≤ R) :
    |(∫ s in (0:ℝ)..R, rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0))-
      rowMean d m v (rowRate d) 0 (fun U => halfSq (∑ i ∈ U, v i))| ≤
      150000*Real.exp 36*τ+4*Real.exp (-R^2/144) := by
  have hτ₀ := h.pos
  let u' := fun s : ℝ => -(d*∑ n ∈ range ⌊rowRate d+rowRate d⌋₊, poissonMass (rowRate d) n*
    freshMean d m v (-s*d/rowRate d) halfSq n)
  have hd (s : ℝ) := rowMean_hasDerivAt (m := m) v (rowRate d) (rowRate_pos (d := d)) (rowRate_floor (d := d)) halfSq s
  have hc : Continuous u' := by
    unfold u' freshMean arrMean pairWeight; fun_prop
  have c₀ := rowMean_continuous (d := d) (m := m) v (fun U => max (∑ i ∈ U, v i) 0)
  have h₁ : ∫ s in (0:ℝ)..R, u' s = rowMean d m v (rowRate d) R (fun U => halfSq (∑ i ∈ U, v i))-
      rowMean d m v (rowRate d) 0 (fun U => halfSq (∑ i ∈ U, v i)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_add (μ := volume) (hc.intervalIntegrable 0 R)
    (c₀.intervalIntegrable 0 R)
  have hR₀ : 0 ≤ R := by linarith
  have h₃ : |∫ s in (0:ℝ)..R, (u' s+rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0))| ≤
      ∫ s in (0:ℝ)..R, (72072*Real.exp 36*τ*Real.exp (-(s/2))+75000*τ^2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hR₀).trans ?_
    refine intervalIntegral.integral_mono_on hR₀ ((hc.add c₀).abs.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    refine (pos_step h hw hτ hs.1 hs.2).trans (add_le_add_left ?_ _)
    have h₄ : 1440*s+63 ≤ 3003*Real.exp (s/2) := by
      have := Real.add_one_le_exp (s/2)
      linarith [hs.1]
    have h₅ : Real.exp (36-s) = Real.exp 36*Real.exp (-(s/2))*Real.exp (-(s/2)) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    have h₆ : Real.exp (s/2)*Real.exp (-(s/2)) = 1 := by rw [← Real.exp_add]; simp
    calc _ ≤ τ*(3003*Real.exp (s/2))*(24*Real.exp (36-s)) := by gcongr
      _ = 72072*Real.exp 36*τ*Real.exp (-(s/2))*(Real.exp (s/2)*Real.exp (-(s/2))) := by
          rw [h₅]; ring
      _ = _ := by rw [h₆,mul_one]
  have h₄ : ∫ s in (0:ℝ)..R, (72072*Real.exp 36*τ*Real.exp (-(s/2))+75000*τ^2) =
      72072*Real.exp 36*τ*(2-2*Real.exp (-(R/2)))+75000*τ^2*R := by
    have hd' (s : ℝ) : HasDerivAt (fun s : ℝ => 72072*Real.exp 36*τ*(-2*Real.exp (-(s/2)))+
        75000*τ^2*s) (72072*Real.exp 36*τ*Real.exp (-(s/2))+75000*τ^2) s := by
      have e₀ : HasDerivAt (fun s : ℝ => -(s/2)) (-(1/2)) s := ((hasDerivAt_id s).div_const 2).neg
      have e := ((e₀.exp.const_mul (-2)).const_mul (72072*Real.exp 36*τ)).add ((hasDerivAt_id s).const_mul (75000*τ^2))
      refine e.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd' s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; ring
  have hend : 0 ≤ rowMean d m v (rowRate d) R (fun U => halfSq (∑ i ∈ U, v i)) ∧
      rowMean d m v (rowRate d) R (fun U => halfSq (∑ i ∈ U, v i)) ≤
        4*Real.exp (-R^2/144) := by
    obtain ⟨k₁,k₂,k₃,-⟩ := hw.use hτ₀.le (abs_of_nonneg hR₀).le
    constructor
    · rw [← finalMean_pool,← pathMean_final]
      exact pathMean_nonneg (h.path (by linarith)) fun _ _ _ => by unfold halfSq; positivity
    · have h₅ := rowMean_le_exp h k₁ k₂ (θ := R/72) (A := 1)
        (f := fun U => halfSq (∑ i ∈ U, v i))
        (by rw [abs_of_nonneg (by positivity)]; have := hw.tilt; nlinarith) (by
          rw [abs_of_nonneg (by positivity)]; have := hw.size; nlinarith) (by norm_num) fun U => by
            set u := ∑ i ∈ U, v i
            rw [one_mul]
            unfold halfSq
            rcases le_total 0 u with h₆ | h₆
            · rw [max_eq_left h₆]
              have h₇ := Real.quadratic_le_exp_of_nonneg h₆
              have h₈ : Real.exp u ≤ Real.exp (R/72*u) :=
                Real.exp_le_exp.mpr (by nlinarith)
              linarith
            · rw [max_eq_right h₆]; norm_num; positivity
      refine h₅.trans ?_
      have h₆ : 36*(R/72)^2-R/72*R = -R^2/144 := by ring
      rw [h₆]; nlinarith [Real.exp_pos (-R^2/144)]
  have h₅ : (∫ s in (0:ℝ)..R, rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0))-
      rowMean d m v (rowRate d) 0 (fun U => halfSq (∑ i ∈ U, v i)) =
      (∫ s in (0:ℝ)..R, (u' s+rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0)))-
        rowMean d m v (rowRate d) R (fun U => halfSq (∑ i ∈ U, v i)) := by
    rw [h₂,h₁]; ring
  rw [h₅]
  refine (abs_sub _ _).trans (add_le_add (h₃.trans ?_) ((abs_of_nonneg hend.1).trans_le hend.2))
  rw [h₄]
  have h₆ : 75000*τ^2*R ≤ 469*τ := by
    have := mul_le_mul_of_nonneg_left hw.tilt hτ₀.le
    nlinarith
  have h₇ : 0 ≤ Real.exp 36*τ*Real.exp (-(R/2)) := by positivity
  have h₈ : τ ≤ Real.exp 36*τ := le_mul_of_one_le_left hτ₀.le (Real.one_le_exp (by norm_num))
  nlinarith

end WindowHomogeneous
