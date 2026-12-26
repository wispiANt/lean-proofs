module

public import CancellativeFive.Moment

@[expose] public section

/-! Finite real inequalities of the support reduction:
the shadow bound for `t ≥ 19`, the padded moment test for `t ≤ 14`, and the
Hessian and common-link comparisons at `t = 17, 18`. -/
namespace CancellativeFive.Replay

noncomputable section

/-- Shadow bound: `(t−1)(t−2)(t−3)/t⁴ < 24/625` for every real `t ≥ 19`. -/
theorem shadow19 {t : ℝ} (ht : 19 ≤ t) : 625*((t-1)*(t-2)*(t-3)) < 24*t^4 := by
  obtain ⟨u, u0, rfl⟩ : ∃ u, 0 ≤ u ∧ t = 19 + u := ⟨t - 19, by linarith, by ring⟩
  have : 24*(19+u)^4 - 625*((19+u-1)*(19+u-2)*(19+u-3)) =
      24*u^4 + 1199*u^3 + 20109*u^2 + 117214*u + 67704 := by ring
  nlinarith [pow_nonneg u0 2, pow_nonneg u0 3, pow_nonneg u0 4]

/-- Padded moment test at `t ≤ 14`: with `1/14 ≤ s ≤ 1/5`, `r ≤ s/5` and
`r ≤ s/14 + (s−1/14)(1/5+1/14)`, the moment product is at most `600/3125`,
strictly unless `s = 1/5`. -/
theorem small14 {s r : ℝ} (s0 : 1/14 ≤ s) (s1 : s < 1/5) (r0 : 0 ≤ r) (ra : r ≤ s/5)
    (rb : r ≤ s/14 + (s-1/14)*(1/5+1/14)) : lin s r * qd s r < 24/125 := by
  have hl : 0 ≤ lin s r := by unfold lin; linarith
  by_contra h
  have h := not_lt.mp h
  by_cases hs : s ≤ 19/140
  · have c := bernW (α := 1/14) (β := 19/140) (w := s) (M := 24/125) (s := fun v => v)
      (r := fun v => v/14 + (v-1/14)*(1/5+1/14)) (by norm_num) ⟨s0, hs⟩
      (fun v => by field_simp; ring) (fun v => by field_simp; ring)
      (by norm_num [lin, qd]) (by norm_num [lin, qd, qm]) (by norm_num [lin, qd, qm])
      (by norm_num [lin, qd]) (Or.inr (by norm_num [lin, qd]))
    have := mono_r (by norm_num) rb hl h
    linarith
  · have c := bernW (α := 19/140) (β := 1/5) (w := s) (M := 24/125) (s := fun v => v)
      (r := fun v => v/5) (by norm_num) ⟨(not_le.mp hs).le, s1.le⟩
      (fun v => by field_simp; ring) (fun v => by field_simp; ring)
      (by norm_num [lin, qd]) (by norm_num [lin, qd, qm]) (by norm_num [lin, qd, qm])
      (by norm_num [lin, qd]) (Or.inl s1)
    have := mono_r (by norm_num) ra hl h
    linarith

/-- A convex quadratic on an interval is below the larger endpoint value. -/
theorem quad_le_max {A B C a b s : ℝ} (hA : 0 ≤ A) (ha : a ≤ s) (hb : s ≤ b) :
    A*s^2 + B*s + C ≤ max (A*a^2 + B*a + C) (A*b^2 + B*b + C) := by
  rcases eq_or_lt_of_le (ha.trans hb) with e | lt
  · have : s = a := le_antisymm (e ▸ hb) ha
    subst this; exact le_max_left _ _
  have hd : 0 < b - a := sub_pos.mpr lt
  have key : A*s^2 + B*s + C ≤
      ((b-s)*(A*a^2 + B*a + C) + (s-a)*(A*b^2 + B*b + C))/(b-a) := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]
  refine key.trans ?_
  rw [div_le_iff₀ hd]
  rcases le_total (A*a^2 + B*a + C) (A*b^2 + B*b + C) with h | h
  · rw [max_eq_right h]; nlinarith [sub_nonneg.mpr ha, sub_nonneg.mpr hb]
  · rw [max_eq_left h]; nlinarith [sub_nonneg.mpr ha, sub_nonneg.mpr hb]

/-- Right side of the Hessian bound at `t` points. -/
def hess (t s : ℝ) : ℝ :=
  10*s^2 + 160*((t*(t-1)*(t-2)*(t-3)/24)/t^4)*((1-s)/(1-1/t))^2 - 800*t/3125

/-- Left side `100 t³ / (3125 binom(t,3))`. -/
def hessL (t : ℝ) : ℝ := 100*t^3/(3125*(t*(t-1)*(t-2)/6))

theorem hess18 {s : ℝ} (s0 : 1/18 ≤ s) (s1 : s ≤ 1/5) : hess 18 s < hessL 18 := by
  have q := quad_le_max (A := 10 + 160*((18*17*16*15/24)/18^4)*(18/17)^2)
    (B := -2*160*((18*17*16*15/24)/18^4)*(18/17)^2)
    (C := 160*((18*17*16*15/24)/18^4)*(18/17)^2 - 800*18/3125) (by norm_num) s0 s1
  have e : ∀ v : ℝ, hess 18 v = (10 + 160*((18*17*16*15/24)/18^4)*(18/17)^2)*v^2
      + (-2*160*((18*17*16*15/24)/18^4)*(18/17)^2)*v
      + (160*((18*17*16*15/24)/18^4)*(18/17)^2 - 800*18/3125) := by
    intro v; unfold hess; field_simp; ring
  rw [e]
  refine lt_of_le_of_lt q (max_lt ?_ ?_) <;> norm_num [hessL]

theorem hess17 {s : ℝ} (s0 : 1/17 + 7/5000 ≤ s) (s1 : s ≤ 1/5) : hess 17 s < hessL 17 := by
  have q := quad_le_max (A := 10 + 160*((17*16*15*14/24)/17^4)*(17/16)^2)
    (B := -2*160*((17*16*15*14/24)/17^4)*(17/16)^2)
    (C := 160*((17*16*15*14/24)/17^4)*(17/16)^2 - 800*17/3125) (by norm_num) s0 s1
  have e : ∀ v : ℝ, hess 17 v = (10 + 160*((17*16*15*14/24)/17^4)*(17/16)^2)*v^2
      + (-2*160*((17*16*15*14/24)/17^4)*(17/16)^2)*v
      + (160*((17*16*15*14/24)/17^4)*(17/16)^2 - 800*17/3125) := by
    intro v; unfold hess; field_simp; ring
  rw [e]
  refine lt_of_le_of_lt q (max_lt ?_ ?_) <;> norm_num [hessL]

/-- The residual seventeen-point estimates of the support reduction with `v < 7/5000`, `√v ≤ 3/80`. -/
theorem residual17 :
    (3/80 : ℝ)^2 ≥ 7/5000 ∧
    2*(13/17^3 + 6*(3/80)/17^2 + (3/17 + 3/80)*(7/5000)) < (3/400 : ℝ) ∧
    hessL 17 > 10*(1/17 + 7/5000)^2 + 6*(3/400)*3125*((17*16*15*14/24)/17^4 - 85/3125) := by
  refine ⟨by norm_num, by norm_num, by norm_num [hessL]⟩

end

end CancellativeFive.Replay
