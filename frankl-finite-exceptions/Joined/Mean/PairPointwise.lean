module

public import Joined.Long.Payment
public import Joined.Mean.FreeError
public import Joined.Mean.Profile

@[expose] public section

/-! The pointwise comparison of §33.2 for a pair. With `t = x - y` the contrast of the two
free scores and `w = e₁ + e₂` the sum of the two errors, the correction `l H χ - g M` pays for
the positive part of the Taylor remainder of each row, up to a square of the own error which
is multiplied by a function of the partner score of small Gaussian mean. -/

open WindowLong

namespace WindowMean

noncomputable def contrastRate (t : ℝ) : ℝ := 32*Real.sqrt (1+t^2)

noncomputable def rowMargin (x : ℝ) : ℝ := 7/16*Real.exp (-(22*(1+|x|)))

/-- The share of a row in the correction: the positive part of the remainder with a margin. -/
noncomputable def rowPart (c δ x e : ℝ) : ℝ :=
  if |e| ≤ 3*δ ∧ 4*δ ≤ |x| then (1+rowMargin x)*(max (taylorRest c x e) 0/gauss c x) else 0

/-- One for `|y| ≤ 2|x|/9`, zero for `|y| ≥ |x|/3`. -/
noncomputable def nearCut (θ : ℝ → ℝ) (x y : ℝ) : ℝ := θ (9*(y/|x|))
/-- One where the partner score is at least three times `max δ |x|`. -/
noncomputable def farCut (θ : ℝ → ℝ) (δ x y : ℝ) : ℝ := 1-θ (y/max δ |x|)
/-- One where the two scores differ by at most `δ`. -/
noncomputable def tieCut (θ : ℝ → ℝ) (δ x y : ℝ) : ℝ := if |x| < 2*δ then 1 else 1-θ (6*(y/|x|))

theorem contrastRate_bounds (t : ℝ) : 0 < contrastRate t ∧ 22*(1+|t|) ≤ contrastRate t ∧
    contrastRate t ≤ 32*(1+|t|) := by
  have h₁ : (1+|t|)*(22/32) ≤ Real.sqrt (1+t^2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← sq_abs t]; nlinarith [sq_nonneg (1-|t|)]
  have h₂ : Real.sqrt (1+t^2) ≤ 1+|t| := by
    rw [Real.sqrt_le_left (by positivity),← sq_abs t]; nlinarith [abs_nonneg t]
  have := abs_nonneg t
  unfold contrastRate
  exact ⟨by positivity,by linarith,by linarith⟩

theorem quad_exp {p : ℝ} (hp : 0 < p) (q z : ℝ) : -(p*z^2)+q*z ≤ q^2/(4*p) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2*p*z-q)]

theorem expPrim_nonneg {A : ℝ} (hA : 0 < A) (u : ℝ) : 0 ≤ expPrim A u := by
  unfold expPrim
  rw [sub_nonneg,le_div_iff₀ hA]
  linarith [Real.add_one_le_exp (A*u)]

theorem expPrim_le {A u : ℝ} (hA : 0 < A) (hu : |u| ≤ 1) :
    expPrim A u ≤ A*Real.exp A*u^2 := by
  have h : Real.exp (A*u)-1-A*u ≤ (A*u)^2*Real.exp A := by
    have key (z : ℝ) : Real.exp z-1-z ≤ z^2*Real.exp |z| := by
      have h₁ : Real.exp z*(1-z) ≤ 1 := by
        calc _ ≤ Real.exp z*Real.exp (-z) := by gcongr; linarith [Real.add_one_le_exp (-z)]
          _ = 1 := by rw [← Real.exp_add]; simp
      have h₂ : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.mpr (le_abs_self z)
      have h₃ := Real.add_one_le_exp z
      rcases le_total 0 z with hz | hz
      · have h₄ : Real.exp z-1 ≤ z*Real.exp z := by linarith
        have h₅ : z ≤ z*Real.exp z := le_mul_of_one_le_right hz (by linarith)
        have h₆ : Real.exp z-1-z ≤ z*(Real.exp z-1) := by linarith
        have h₇ := mul_le_mul_of_nonneg_left h₄ hz
        rw [abs_of_nonneg hz]; nlinarith
      · have h₄ : 1 ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg _)
        have h₅ : Real.exp z ≤ 1+z+z^2 := by
          have h₆ : Real.exp z*(1-z) ≤ 1 := h₁
          by_contra hn
          have h₇ : (1+z+z^2)*(1-z) < 1 := by
            calc _ < Real.exp z*(1-z) := mul_lt_mul_of_pos_right (not_le.mp hn) (by linarith)
              _ ≤ 1 := h₁
          have : (1+z+z^2)*(1-z) = 1-z^3 := by ring
          have h₈ : z^3 ≤ 0 := by nlinarith [sq_nonneg z]
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h₄ (sq_nonneg z)]
    refine (key (A*u)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
    rw [abs_mul,abs_of_pos hA]; exact mul_le_of_le_one_right hA.le hu
  have e : expPrim A u = (Real.exp (A*u)-1-A*u)/A := by unfold expPrim; field_simp
  rw [e,div_le_iff₀ hA]
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The remainder relative to `φ` grows at most exponentially in the score. -/
theorem rowPart_bound {c δ : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) (hδ : 0 < δ) (hδ' : δ < 1/20) (x e : ℝ) :
    0 ≤ rowPart c δ x e ∧ rowPart c δ x e ≤ 2*Real.exp (24*(1+|x|)) := by
  have hm : 0 < rowMargin x := by unfold rowMargin; positivity
  have hm₁ : rowMargin x ≤ 1 := by
    unfold rowMargin
    have : Real.exp (-(22*(1+|x|))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := abs_nonneg x; linarith)
    linarith
  have hg := gauss_pos c x
  unfold rowPart
  split_ifs with h
  · refine ⟨by positivity,?_⟩
    have hA : 0 < 12*(|x|+1) := by positivity
    have he : |e| ≤ 1 := by linarith [h.1]
    have hAc : 2*c*(|x|+1) ≤ 12*(|x|+1) := by
      have := abs_nonneg x; gcongr; linarith
    have h₁ := contrast_alpha (by linarith) hAc he
    have h₂ := expPrim_nonneg hA e
    have h₃ : max (taylorRest c x e) 0/gauss c x ≤ expPrim (12*(|x|+1)) e := by
      rw [div_le_iff₀ hg,mul_comm]
      refine max_le (h₁.trans ?_) (by positivity)
      gcongr
      have : 0 < Real.exp (-(12*(|x|+1)/2)) := Real.exp_pos _
      exact mul_le_of_le_one_left h₂ (by linarith)
    have h₄ := expPrim_le hA he
    have h₅ : 12*(|x|+1) ≤ Real.exp (12*(|x|+1)) := by linarith [Real.add_one_le_exp (12*(|x|+1))]
    have h₆ : e^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) he
    calc _ ≤ (1+1)*(12*(|x|+1)*Real.exp (12*(|x|+1))*1) := by
          gcongr
          exact h₃.trans (h₄.trans (by gcongr))
      _ ≤ (1+1)*(Real.exp (12*(|x|+1))*Real.exp (12*(|x|+1))*1) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · exact ⟨le_rfl,by positivity⟩

/-- The square of the partner error is paid with the weight of the partner. -/
theorem cross_cost {c K : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) {H : ℝ → ℝ} (hK : 0 ≤ K)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ K*Real.exp (-(c*t^2/5))) (t y : ℝ) (hy : 2*|y| ≤ |t|) :
    H t*(8*contrastRate t*Real.exp (7/2*contrastRate t)) ≤
      8*K*Real.exp 80000*lineWeight c (6+c) y := by
  obtain ⟨h₀,-,h₁⟩ := contrastRate_bounds t
  have h₂ : contrastRate t ≤ Real.exp (contrastRate t) := by
    linarith [Real.add_one_le_exp (contrastRate t)]
  have ht := abs_nonneg t
  have hy₀ := abs_nonneg y
  have key : -(c*t^2/5)+contrastRate t+7/2*contrastRate t ≤ 80000+(-(c*y^2)/2-(6+c)*|y|) := by
    have e₁ : c*y^2 ≤ c*t^2/4 := by
      rw [← sq_abs y,← sq_abs t]
      have : (2*|y|)^2 ≤ |t|^2 := pow_le_pow_left₀ (by positivity) hy 2
      nlinarith
    have e₂ : (6+c)*|y| ≤ 6*|t| := by nlinarith
    have e₃ : 3/40*t^2 ≤ c*(3/40*t^2) := le_mul_of_one_le_left (by positivity) hc
    have e₄ := quad_exp (p := 3/40) (by norm_num) 150 |t|
    rw [sq_abs] at e₄
    norm_num at e₄
    linarith
  calc _ ≤ (K*Real.exp (-(c*t^2/5)))*(8*Real.exp (contrastRate t)*Real.exp (7/2*contrastRate t)) := by
        gcongr; exact (hH t).2
    _ = 8*K*Real.exp (-(c*t^2/5)+contrastRate t+7/2*contrastRate t) := by
        rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ 8*K*Real.exp (80000+(-(c*y^2)/2-(6+c)*|y|)) := by gcongr
    _ = _ := by unfold lineWeight; rw [Real.exp_add]; ring

variable {θ : ℝ → ℝ}

theorem nearCut_support (h0 : ∀ x, 3 ≤ |x| → θ x = 0) {x y : ℝ} (hx : 0 < |x|)
    (h : nearCut θ x y ≠ 0) : 3*|y| < |x| := by
  by_contra hn
  refine h (h0 _ ?_)
  rw [abs_mul,abs_div,abs_abs]
  norm_num
  rw [← mul_div_assoc,le_div_iff₀ hx]; linarith [not_lt.mp hn]

/-- One row, both errors small. -/
theorem near_row {c δ K : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) (hδ : 0 < δ) (hδ' : δ < 1/20)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (h0 : ∀ x, 3 ≤ |x| → θ x = 0) {H : ℝ → ℝ} (hK : 0 ≤ K)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ K*Real.exp (-(c*t^2/5))) (x y t e f : ℝ) (ht : |t| = |x-y|)
    (he : |e| ≤ 3*δ) :
    rowPart c δ x e*(nearCut θ x y*H t) ≤
      nearCut θ x y*(if 4*δ ≤ |x| then 1 else 0)*(H t*expPrim (contrastRate t) (e+f)) +
        8*K*Real.exp 80000*lineWeight c (6+c) y*f^2*farCut θ δ y x := by
  have hfar₀ : 0 ≤ farCut θ δ y x := by unfold farCut; linarith [(hθ (x/max δ |y|)).2]
  have hc₀ : 0 ≤ 8*K*Real.exp 80000*lineWeight c (6+c) y*f^2*farCut θ δ y x := by
    have := (lineWeight_pos c (6+c) y).le
    positivity
  obtain ⟨hA₀,hA₁,hA₂⟩ := contrastRate_bounds t
  have hχ := expPrim_nonneg hA₀ (e+f)
  have hs : 0 ≤ nearCut θ x y ∧ nearCut θ x y ≤ 1 := hθ _
  have hHt := (hH t).1
  by_cases hx : 4*δ ≤ |x|
  swap
  · have : rowPart c δ x e = 0 := by unfold rowPart; rw [ite_eq_right]; exact fun h => hx h.2
    rw [this,ite_eq_right hx]; simpa using hc₀
  rw [ite_eq_left hx,mul_one]
  by_cases hz : nearCut θ x y = 0
  · rw [hz]; simpa using hc₀
  have hx₀ : 0 < |x| := by linarith
  have hy := nearCut_support h0 hx₀ hz
  have hty : 2*|x|/3 ≤ |t| ∧ |t| ≤ 4*|x|/3 := by
    rw [ht]
    exact ⟨by linarith [abs_sub_abs_le_abs_sub x y],by linarith [abs_sub x y]⟩
  have hfar : farCut θ δ y x = 1 := by
    unfold farCut
    rw [h0,sub_zero]
    have hm : 0 < max δ |y| := lt_max_of_lt_left hδ
    rw [abs_div,abs_of_pos hm,le_div_iff₀ hm]
    rcases max_choice δ |y| with h | h <;> rw [h] <;> linarith
  rw [hfar,mul_one]
  have hAx : 2*c*(|x|+1) ≤ contrastRate t := by
    have : 2*c*(|x|+1) ≤ 12*(|x|+1) := by gcongr; linarith
    linarith
  have hm : 0 < rowMargin x := by unfold rowMargin; positivity
  have hm₁ : rowMargin x ≤ 1 := by
    unfold rowMargin
    have : Real.exp (-(22*(1+|x|))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hρ : rowMargin x ≤ 7/16*Real.exp (-(contrastRate t/2)) := by
    unfold rowMargin; gcongr; linarith
  have hpay := positive_part_paid (w := f) (by linarith) hAx (by linarith : |e| ≤ 1) hρ hm₁
  have hg := gauss_pos c x
  set χ := expPrim (contrastRate t) (e+f)
  set Z := 8*contrastRate t*Real.exp (7/2*contrastRate t)*f^2 with hZ
  have hZ₀ : 0 ≤ Z := by positivity
  have h₁ : rowPart c δ x e ≤ χ+Z := by
    unfold rowPart
    rw [ite_eq_left ⟨he,hx⟩]
    have h₂ : max (taylorRest c x e) 0/gauss c x ≤ (1-rowMargin x)*(χ+Z) := by
      rw [div_le_iff₀ hg]; linarith
    calc _ ≤ (1+rowMargin x)*((1-rowMargin x)*(χ+Z)) := by gcongr
      _ = (1-rowMargin x^2)*(χ+Z) := by ring
      _ ≤ 1*(χ+Z) := by gcongr; linarith [sq_nonneg (rowMargin x)]
      _ = _ := one_mul _
  have h₃ := cross_cost hc hc' hK hH t y (by linarith)
  calc _ ≤ (χ+Z)*(nearCut θ x y*H t) := by gcongr; exact mul_nonneg hs.1 hHt
    _ = nearCut θ x y*(H t*χ)+nearCut θ x y*(H t*Z) := by ring
    _ ≤ nearCut θ x y*(H t*χ)+1*(H t*Z) := by gcongr; exact hs.2
    _ = nearCut θ x y*(H t*χ)+
        (H t*(8*contrastRate t*Real.exp (7/2*contrastRate t)))*f^2 := by rw [hZ]; ring
    _ ≤ _ := by gcongr

theorem tieCut_one (h0 : ∀ x, 3 ≤ |x| → θ x = 0) {δ x y : ℝ} (hδ : 0 < δ) (h : |x-y| ≤ δ) :
    tieCut θ δ x y = 1 := by
  unfold tieCut
  split_ifs with hx
  · rfl
  rw [not_lt] at hx
  have hx₀ : 0 < |x| := by linarith
  rw [h0,sub_zero]
  rw [abs_mul,abs_div,abs_abs]
  norm_num
  rw [← mul_div_assoc,le_div_iff₀ hx₀]
  linarith [abs_sub_abs_le_abs_sub x y]

/-- What one row takes from the correction. -/
noncomputable def rowTake (θ H : ℝ → ℝ) (c δ K ε K₂ x e y : ℝ) : ℝ :=
  rowPart c δ x e*(nearCut θ x y*H (x-y)) -
    (if |e| ≤ 3*δ then e^2 else 0)*(8*K*Real.exp 80000*lineWeight c (6+c) x*farCut θ δ x y +
      4*ε*tieCut θ δ x y) - (if |e| ≤ 3*δ then 0 else K₂)

/-- The share of a row is bounded when the partner score is small. -/
theorem near_bounded {c δ K : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) (hδ : 0 < δ) (hδ' : δ < 1/20)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (h0 : ∀ x, 3 ≤ |x| → θ x = 0) {H : ℝ → ℝ} (hK : 0 ≤ K)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ K*Real.exp (-(c*t^2/5))) (x y e : ℝ) :
    rowPart c δ x e*(nearCut θ x y*H (x-y)) ≤ 2*K*Real.exp 1700 := by
  have hs : 0 ≤ nearCut θ x y ∧ nearCut θ x y ≤ 1 := hθ _
  obtain ⟨r₀,r₁⟩ := rowPart_bound hc hc' hδ hδ' x e
  have hpos : 0 ≤ 2*K*Real.exp 1700 := by positivity
  by_cases hx : 4*δ ≤ |x|
  swap
  · have : rowPart c δ x e = 0 := by unfold rowPart; rw [ite_eq_right]; exact fun h => hx h.2
    rw [this]; simpa using hpos
  by_cases hz : nearCut θ x y = 0
  · rw [hz]; simpa using hpos
  have hy := nearCut_support h0 (by linarith) hz
  have hty : |x| ≤ 3/2*|x-y| := by linarith [abs_sub_abs_le_abs_sub x y]
  have key : 24*(1+|x|)+-(c*(x-y)^2/5) ≤ 1700 := by
    have e₁ : 1/5*(x-y)^2 ≤ c*(1/5*(x-y)^2) := le_mul_of_one_le_left (by positivity) hc
    have e₂ := quad_exp (p := 1/5) (by norm_num) 36 |x-y|
    rw [sq_abs] at e₂
    norm_num at e₂
    linarith
  calc _ ≤ (2*Real.exp (24*(1+|x|)))*(1*(K*Real.exp (-(c*(x-y)^2/5)))) := by
        have := (hH (x-y)).2
        have := (hH (x-y)).1
        gcongr
        · exact mul_nonneg hs.1 this
        · exact hs.2
    _ = 2*K*Real.exp (24*(1+|x|)+-(c*(x-y)^2/5)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- **The correction pays both rows**, for all scores and all errors. -/
theorem pair_pointwise {c δ K ε K₃ : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) (hδ : 0 < δ) (hδ' : δ < 1/20)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (h0 : ∀ x, 3 ≤ |x| → θ x = 0) {H l g M : ℝ → ℝ}
    {χ : ℝ → ℝ → ℝ} (hK : 0 ≤ K) (hH : ∀ t, 0 ≤ H t ∧ H t ≤ K*Real.exp (-(c*t^2/5)))
    (heven : ∀ t, H (-t) = H t)
    (hl : ∀ t, 0 ≤ l t) (hl₁ : ∀ t, 2*δ ≤ |t| → l t = 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 2)
    (hg₀ : ∀ t, δ < |t| → g t = 0) (hχ : ∀ t w, 0 ≤ χ t w)
    (hχ₁ : ∀ t w, |w| ≤ 1 → χ t w = expPrim (contrastRate t) w) (hε : 0 ≤ ε) (hK₃ : 0 ≤ K₃)
    (hM : ∀ w, |w| ≤ 6*δ → |M w| ≤ ε*w^2) (hM' : ∀ w, |M w| ≤ K₃) (x y e f : ℝ) :
    rowTake θ H c δ K ε (2*K₃+2*K*Real.exp 1700) x e y +
      rowTake θ H c δ K ε (2*K₃+2*K*Real.exp 1700) y f x ≤
        l (x-y)*H (x-y)*χ (x-y) (e+f) - g (x-y)*M (e+f) := by
  have hfar (x y : ℝ) : 0 ≤ farCut θ δ x y := by unfold farCut; linarith [(hθ (y/max δ |x|)).2]
  have htie (x y : ℝ) : 0 ≤ tieCut θ δ x y := by
    unfold tieCut; split_ifs <;> linarith [(hθ (6*(y/|x|))).2]
  set K₂ := 2*K₃+2*K*Real.exp 1700 with hK₂
  have hnb := near_bounded hc hc' hδ hδ' hθ h0 hK hH
  set k := 8*K*Real.exp 80000 with hk
  have hk₀ : 0 ≤ k := by positivity
  have hw (x : ℝ) : 0 ≤ lineWeight c (6+c) x := (lineWeight_pos _ _ _).le
  have hgM : -(g (x-y)*M (e+f)) ≥ -(2*K₃) := by
    have : |g (x-y)*M (e+f)| ≤ 2*K₃ := by
      rw [abs_mul,abs_of_nonneg (hg _).1]
      exact mul_le_mul (hg _).2 (hM' _) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp this).2]
  have hcorr : 0 ≤ l (x-y)*H (x-y)*χ (x-y) (e+f) :=
    mul_nonneg (mul_nonneg (hl _) (hH _).1) (hχ _ _)
  have hcost (x e y : ℝ) : 0 ≤ (if |e| ≤ 3*δ then e^2 else 0)*
      (k*lineWeight c (6+c) x*farCut θ δ x y+4*ε*tieCut θ δ x y) := by
    have := hfar x y; have := htie x y; have := hw x
    split_ifs <;> positivity
  have hbig (x e y : ℝ) (h : ¬|e| ≤ 3*δ) : rowTake θ H c δ K ε K₂ x e y ≤ -K₂ := by
    have : rowPart c δ x e = 0 := by unfold rowPart; rw [ite_eq_right]; exact fun k => h k.1
    unfold rowTake; rw [this,ite_eq_right h,ite_eq_right h]; simp
  have hany (x e y : ℝ) : rowTake θ H c δ K ε K₂ x e y ≤ 2*K*Real.exp 1700 := by
    have h₁ : 0 ≤ if |e| ≤ 3*δ then 0 else K₂ := by split_ifs <;> positivity
    unfold rowTake
    linarith [hnb x y e,hcost x e y]
  by_cases he : |e| ≤ 3*δ
  swap
  · linarith [hbig x e y he,hany y f x]
  by_cases hf : |f| ≤ 3*δ
  swap
  · linarith [hbig y f x hf,hany x e y]
  have hef : |e+f| ≤ 6*δ := (abs_add_le _ _).trans (by linarith)
  have hsw : |x-y| = |y-x| := abs_sub_comm _ _
  have hH' : H (y-x) = H (x-y) := by rw [← heven]; ring_nf
  have r₁ := near_row hc hc' hδ hδ' hθ h0 hK hH x y (x-y) e f rfl he
  have r₂ := near_row hc hc' hδ hδ' hθ h0 hK hH y x (x-y) f e hsw hf
  rw [add_comm f e] at r₂
  set u := H (x-y)*expPrim (contrastRate (x-y)) (e+f)
  have hu : 0 ≤ u := mul_nonneg (hH _).1 (expPrim_nonneg (contrastRate_bounds _).1 _)
  have hsum : nearCut θ x y*(if 4*δ ≤ |x| then 1 else 0)*u +
      nearCut θ y x*(if 4*δ ≤ |y| then 1 else 0)*u ≤ l (x-y)*u := by
    have side (x y t : ℝ) (ht : |t| = |x-y|) (hx : 4*δ ≤ |x|) (hn : nearCut θ x y ≠ 0) :
        l t = 1 ∧ (nearCut θ y x*(if 4*δ ≤ |y| then 1 else 0) = 0) := by
      have hy := nearCut_support h0 (by linarith) hn
      refine ⟨hl₁ _ ?_,?_⟩
      · rw [ht]; linarith [abs_sub_abs_le_abs_sub x y]
      · split_ifs with hy'
        · by_contra h
          have := nearCut_support h0 (x := y) (y := x) (by linarith) fun h' => h (by rw [h']; simp)
          linarith
        · simp
    have hle (x y : ℝ) : nearCut θ x y*(if 4*δ ≤ |x| then 1 else 0) ≤ 1 := by
      have := hθ (9*(y/|x|))
      unfold nearCut
      split_ifs <;> linarith
    by_cases h₁ : nearCut θ x y*(if 4*δ ≤ |x| then 1 else 0) = 0
    · by_cases h₂ : nearCut θ y x*(if 4*δ ≤ |y| then 1 else 0) = 0
      · rw [h₁,h₂]; simpa using mul_nonneg (hl _) hu
      · have hy : 4*δ ≤ |y| := by by_contra h; exact h₂ (by rw [ite_eq_right h]; simp)
        rw [h₁,(side y x (x-y) hsw hy (fun h => h₂ (by rw [h]; simp))).1,zero_mul,zero_add]
        exact mul_le_mul_of_nonneg_right (hle y x) hu
    · have hx : 4*δ ≤ |x| := by by_contra h; exact h₁ (by rw [ite_eq_right h]; simp)
      obtain ⟨h₂,h₃⟩ := side x y (x-y) rfl hx (fun h => h₁ (by rw [h]; simp))
      rw [h₂,h₃,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_right (hle x y) hu
  have hMt : g (x-y)*M (e+f) ≤ 4*ε*tieCut θ δ x y*e^2+4*ε*tieCut θ δ y x*f^2 := by
    by_cases ht : |x-y| ≤ δ
    · rw [tieCut_one h0 hδ ht,tieCut_one h0 hδ (hsw ▸ ht)]
      calc _ ≤ g (x-y)*(ε*(e+f)^2) := by
            have := (hg (x-y)).1
            gcongr
            exact (le_abs_self _).trans (hM _ hef)
        _ ≤ 2*(ε*(e+f)^2) := by gcongr; exact (hg _).2
        _ ≤ 2*(ε*(2*e^2+2*f^2)) := by gcongr; nlinarith [sq_nonneg (e-f)]
        _ = _ := by ring
    · rw [hg₀ _ (not_le.mp ht),zero_mul]
      have := htie x y; have := htie y x
      positivity
  rw [hχ₁ _ _ (by linarith),mul_assoc]
  unfold rowTake
  rw [ite_eq_left he,ite_eq_left hf,ite_eq_left he,ite_eq_left hf,hH']
  change _ ≤ l (x-y)*u-_
  linarith

end WindowMean
