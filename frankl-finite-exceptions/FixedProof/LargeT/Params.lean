module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace LargeT

/-- `a = 1 / (1 + ρ + … + ρ^(r-1))` -/
noncomputable def pa (r : ℕ) (ρ : ℝ) : ℝ := (∑ i ∈ range r, ρ ^ i)⁻¹

/-- The parameters `ρ, a, b, w` that belong to `r, n, t, d`. All estimates of the proof depend only on `r` and `c`. -/
structure Par (r : ℕ) (c : ℝ) (n t d : ℕ) (ρ a b w : ℝ) : Prop where
  r3 : 3 ≤ r
  c0 : 0 < c
  t1 : 1 ≤ t
  rlo : 1 + c ≤ ρ
  rhi : ρ ≤ 1 / c
  ha : a = pa r ρ
  hb : b = ρ ^ (r - 1) * a
  alo : c ≤ a
  ahi : r * a ≤ 1 - c
  blo : 1 + c ≤ r * b
  bhi : b ≤ 1 - c
  wt : w * (1 - r * a) = t
  wd : w * a + (n - w) * b = d
  whi : c * w ≤ t
  nw : c * n ≤ n - w
  mar : c * n ≤ r * d + t - n

section
variable {r : ℕ} {ρ : ℝ}

theorem geom_pos (hr : 1 ≤ r) (h : 1 ≤ ρ) : 0 < ∑ i ∈ range r, ρ ^ i :=
  sum_pos (fun _ _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩

theorem pa_pos (hr : 1 ≤ r) (h : 1 ≤ ρ) : 0 < pa r ρ := inv_pos.mpr (geom_pos hr h)

theorem pa_mul (hr : 1 ≤ r) (h : 1 ≤ ρ) : pa r ρ * (ρ ^ r - 1) = ρ - 1 := by
  rw [← geom_sum_mul, pa, inv_mul_cancel_left₀ (geom_pos hr h).ne']

theorem pa_top (hr : 1 ≤ r) (h : 1 ≤ ρ) : 1 - pa r ρ = ρ * (1 - ρ ^ (r - 1) * pa r ρ) := by
  have h1 := pa_mul hr h
  have h2 : ρ ^ r = ρ * ρ ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h2] at h1; linarith

/-- `1/a ≥ r - 1 + ρ^(r-1)` -/
theorem pa_inv_ge (hr : 1 ≤ r) (h : 1 ≤ ρ) : (r:ℝ) - 1 + ρ ^ (r - 1) ≤ (pa r ρ)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [pa, inv_inv, sum_range_succ]
  have : ∑ _i ∈ range m, (1:ℝ) ≤ ∑ i ∈ range m, ρ ^ i := sum_le_sum fun i _ => one_le_pow₀ h
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
  simp only [Nat.add_sub_cancel]; push_cast; linarith

theorem pa_inv_le (h : 1 ≤ ρ) : (pa r ρ)⁻¹ ≤ r * ρ ^ r := by
  rw [pa, inv_inv]
  calc _ ≤ ∑ _i ∈ range r, ρ ^ r := sum_le_sum fun i hi => pow_le_pow_right₀ h (mem_range.mp hi).le
    _ = _ := by simp

theorem pa_le_inv (hr : 2 ≤ r) (h : 1 ≤ ρ) : pa r ρ ≤ 1 / ρ := by
  have h1 := pa_inv_ge (r := r) (by omega) h
  have h2 : ρ ≤ ρ ^ (r - 1) := le_self_pow₀ h (by omega)
  have h3 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h4 := pa_pos (r := r) (by omega) h
  rw [le_div_iff₀ (by linarith)]
  have : ρ ≤ (pa r ρ)⁻¹ := by linarith
  calc _ ≤ pa r ρ * (pa r ρ)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ h4.ne'

theorem pa_cont : ContinuousOn (pa r) (Set.Ici 1) := by
  by_cases hr : r = 0
  · subst hr
    have : pa 0 = fun _ => 0 := by funext x; simp [pa]
    rw [this]; exact continuousOn_const
  · have h1 : Continuous fun ρ : ℝ => ∑ i ∈ range r, ρ ^ i := by fun_prop
    exact ContinuousOn.inv₀ h1.continuousOn fun x hx => (geom_pos (by omega) hx).ne'
end


theorem exists_root {r : ℕ} (hr : 3 ≤ r) {η n t d : ℝ} (hη : 0 < η) (ht : 0 < t) (hn : 0 < n)
    (h1 : η * n ≤ n - d - t) (h2 : η * n ≤ r * d + t - n) :
    ∃ ρ : ℝ, 1 < ρ ∧ t * pa r ρ + ((1 - r * pa r ρ) * n - t) * (ρ ^ (r-1) * pa r ρ) = d * (1 - r * pa r ρ) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hηn : 0 < η * n := by positivity
  have hd : 0 < d := by nlinarith
  have hnt : 0 < n - t := by linarith
  -- the point where w = n
  obtain ⟨ρn, hρn, ea⟩ : ∃ ρn ∈ Set.Icc (1:ℝ) (r * n / (n - t)), pa r ρn = (n - t) / (r * n) := by
    have hR : 1 ≤ r * n / (n - t) := by rw [one_le_div hnt]; nlinarith
    have := intermediate_value_Icc' hR (pa_cont (r := r) |>.mono fun x (hx : x ∈ Set.Icc _ _) => hx.1)
    obtain ⟨x, hx, e⟩ := this (show (n - t) / (r * n) ∈ _ from by
      constructor
      · refine (pa_le_inv (by omega) hR).trans ?_
        rw [one_div, inv_div]
      · simp only [pa, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
        rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity)]; linarith)
    exact ⟨x, hx, e⟩
  have hρ1 : 1 < ρn := by
    refine lt_of_le_of_ne hρn.1 fun e => ?_
    rw [← e] at ea
    simp only [pa, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at ea
    rw [eq_div_iff (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity)] at ea; linarith
  set ψ : ℝ → ℝ := fun ρ => t * pa r ρ + ((1 - r * pa r ρ) * n - t) * (ρ ^ (r-1) * pa r ρ) - d * (1 - r * pa r ρ)
    with hψ
  set R := max ρn ((r + 1) / η) with hRdef
  have hR1 : 1 ≤ R := hρ1.le.trans (le_max_left _ _)
  have hc : ContinuousOn ψ (Set.Icc ρn R) := by
    have h3 : ContinuousOn (pa r) (Set.Icc ρn R) := pa_cont.mono fun x hx => hρ1.le.trans hx.1
    simp only [hψ]; fun_prop
  have lo : ψ ρn ≤ 0 := by
    have h4 : r * pa r ρn * n = n - t := by rw [ea]; field_simp
    have h5 : (1 - r * pa r ρn) * n - t = 0 := by linarith
    simp only [hψ, h5, zero_mul, add_zero]
    refine nonpos_of_mul_nonpos_left (b := r * n) ?_ (by positivity)
    have h6 : (1 - r * pa r ρn) * n = t := by linarith
    calc _ = t * (r * pa r ρn * n) - r * d * ((1 - r * pa r ρn) * n) := by ring
      _ = t * ((n - t) - r * d) := by rw [h4, h6]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
  have hi : 0 ≤ ψ R := by
    have p0 := pa_pos (r := r) (by omega) hR1
    have p1 := pa_le_inv (r := r) (by omega) hR1
    have p2 := pa_top (r := r) (by omega) hR1
    have hR0 : 0 < R := by linarith
    have p3 : 1 / R ≤ η / (r + 1) := by
      rw [div_le_div_iff₀ hR0 (by positivity), one_mul]
      have : (r + 1) / η ≤ R := le_max_right _ _
      rwa [div_le_iff₀ hη, mul_comm] at this
    set A := pa r R
    set B := R ^ (r-1) * A
    have p4 : 1 - B ≤ 1 / R := by rw [le_div_iff₀ hR0]; nlinarith
    have p5 : B ≤ 1 := by nlinarith [show A ≤ 1 from p1.trans (by rw [div_le_one hR0]; exact hR1)]
    have p6 : 0 ≤ B := by positivity
    set e := 1 / R
    have p7 : (r + 1) * e ≤ η := by rwa [le_div_iff₀ (by positivity), mul_comm] at p3
    simp only [hψ]
    have q1 : 0 ≤ t * A := by positivity
    have q2 : 0 ≤ d * (r * A) := by positivity
    have q3 : 0 ≤ r * A * n * (1 - B) := mul_nonneg (by positivity) (by linarith)
    have q4 : (n - t) * (1 - B) ≤ n * e := mul_le_mul (by linarith) p4 (by linarith) hn.le
    have q5 : r * A * n ≤ r * e * n := by gcongr
    nlinarith
  obtain ⟨ρ, h3, h4⟩ := intermediate_value_Icc (le_max_left _ _ : ρn ≤ R) hc ⟨lo, hi⟩
  refine ⟨ρ, hρ1.trans_le h3.1, ?_⟩
  simp only [hψ] at h4; linarith

/-- lower bounds for `b` and `n - w` -/
theorem par_low {r a b w n t d η : ℝ} (hr : 1 ≤ r) (hη : 0 < η) (hn : 0 < n) (w0 : 0 < w) (b1 : b < 1)
    (rb : 1 < r * b) (wt : w * (1 - r * a) = t) (wd : w * a + (n - w) * b = d) (h2 : η * n ≤ r * d + t - n) :
    1 + η ≤ r * b ∧ η * n / r ≤ n - w := by
  have m1 : (n - w) * (r * b - 1) = r * d - n + t := by linear_combination r * wd + wt
  have ηn : 0 < η * n := by positivity
  have nw0 : 0 < n - w := by
    by_contra h; push Not at h
    have : (n - w) * (r * b - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  constructor
  · by_contra h; push Not at h
    have h3 : (n - w) * (r * b - 1) ≤ n * (r * b - 1) := by
      refine mul_le_mul_of_nonneg_right ?_ ?_ <;> linarith
    have h4 : n * (r * b - 1) < n * η := mul_lt_mul_of_pos_left (by linarith) hn
    linarith
  · rw [div_le_iff₀ (by linarith)]
    have h5 : r * b ≤ r * 1 := mul_le_mul_of_nonneg_left b1.le (by linarith)
    have : (n - w) * (r * b - 1) ≤ (n - w) * r := mul_le_mul_of_nonneg_left (by linarith) nw0.le
    linarith

/-- upper bound for `ρ` -/
theorem par_high {r ρ a b w n t d η : ℝ} (hr : 1 ≤ r) (hη : 0 < η) (hn : 0 < n) (w0 : 0 < w) (hρ : 1 < ρ)
    (a0 : 0 < a) (b1 : b < 1) (htn : t ≤ n)
    (a1 : a * ρ ≤ 1) (top : 1 - a = ρ * (1 - b))
    (wt : w * (1 - r * a) = t) (wd : w * a + (n - w) * b = d) (h1 : η * n ≤ n - d - t) :
    ρ * η ≤ 2 * (r + r * η) := by
  by_cases hq : (r - 1) * a ≤ η / 2 * (1 - r * a)
  · have h3 : w * (1 - a) - t ≤ η * n / 2 := by
      have e : w * (1 - a) - t = w * ((r - 1) * a) := by rw [← wt]; ring
      rw [e]
      calc _ ≤ w * (η / 2 * (1 - r * a)) := by gcongr
        _ = η / 2 * t := by rw [← wt]; ring
        _ ≤ η / 2 * n := by gcongr
        _ = _ := by ring
    have h4 : (n - w) * (1 - b) ≤ n * (1 - b) := by
      refine mul_le_mul_of_nonneg_right ?_ ?_ <;> linarith
    have h5 : η / 2 ≤ 1 - b := by
      have : η * n / 2 ≤ n * (1 - b) := by linarith
      refine le_of_mul_le_mul_left ?_ hn
      linarith
    have h6 : ρ * (η / 2) ≤ ρ * (1 - b) := by gcongr
    have : 0 ≤ r * η := by positivity
    linarith
  · push Not at hq
    have h4 : η / 2 < (r + r * η) * a := by
      have e1 : 0 < (r * a) * η := by positivity
      nlinarith
    have h5 : η / 2 * ρ ≤ (r + r * η) * a * ρ := by gcongr
    have h6 : (r + r * η) * (a * ρ) ≤ (r + r * η) * 1 := by gcongr
    linarith

/-- **Lemma 1** -/
theorem exists_par {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ n t d : ℕ, 1 ≤ t → 1 ≤ n → η * n ≤ n - d - t → η * n ≤ r * d + t - n →
      ∃ ρ a b w : ℝ, Par r c n t d ρ a b w := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (0:ℝ) < r := by linarith
  obtain ⟨c1, c1p, hc1⟩ : ∃ c1 : ℝ, 0 < c1 ∧ c1 = Real.exp (Real.log (1 + η) / r) - 1 := by
    refine ⟨_, ?_, rfl⟩
    have : 0 < Real.log (1 + η) / r := div_pos (Real.log_pos (by linarith)) (by positivity)
    have := Real.add_one_lt_exp this.ne'
    linarith
  obtain ⟨R, hR0, hRη⟩ : ∃ R : ℝ, 0 < R ∧ R * η = 2 * (r + r * η) :=
    ⟨2 * (r + r * η) / η, by positivity, by field_simp⟩
  obtain ⟨c, hc0, k1, k2, k3, k4⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c1 ∧ c ≤ 1 / R / 2 ∧ c ≤ 1 / (r * R ^ r) ∧
      c ≤ η / (r + η) :=
    ⟨min c1 (min (1 / R / 2) (min (1 / (r * R ^ r)) (η / (r + η)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have k5 : c ≤ η / r := k4.trans (by gcongr; linarith)
  have k6 : c ≤ η := k5.trans (div_le_self hη.le (by linarith))
  refine ⟨c, hc0, fun n t d ht hn h1 h2 => ?_⟩
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  obtain ⟨ρ, hρ, e⟩ := exists_root hr hη (by linarith : (0:ℝ) < t) n0 h1 h2
  have a0 := pa_pos (r := r) (by omega) hρ.le
  have a1 := pa_le_inv (r := r) (by omega) hρ.le
  have a2 := pa_top (r := r) (by omega) hρ.le
  have a3 := pa_inv_ge (r := r) (by omega) hρ.le
  have a4 := pa_inv_le (r := r) hρ.le
  have a5 : (pa r ρ)⁻¹ ≤ r * ρ ^ (r-1) := by
    rw [pa, inv_inv]
    calc _ ≤ ∑ _i ∈ range r, ρ ^ (r-1) := sum_le_sum fun i hi =>
          pow_le_pow_right₀ hρ.le (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  obtain ⟨a, ha⟩ : ∃ a, a = pa r ρ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ρ ^ (r-1) * a := ⟨_, rfl⟩
  rw [← ha] at a0 a1 a2 a3 a4 a5 e
  rw [← hb] at a2 e
  have hd0 : (0:ℝ) ≤ d := by positivity
  have pw1 : 1 < ρ ^ (r-1) := one_lt_pow₀ hρ (by omega)
  have ainv : a⁻¹ * a = 1 := inv_mul_cancel₀ a0.ne'
  have ra1 : r * a < 1 := by
    rw [← ainv]; exact mul_lt_mul_of_pos_right (by linarith) a0
  have hra : 0 < 1 - r * a := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = t / (1 - r * a) := ⟨_, rfl⟩
  have wt : w * (1 - r * a) = t := by rw [hw]; field_simp
  have w0 : 0 < w := by rw [hw]; positivity
  have wd : w * a + (n - w) * b = d := by
    have : (w * a + (n - w) * b - d) * (1 - r * a) = 0 := by
      calc _ = (w * (1 - r*a)) * a + ((1 - r * a) * n - w * (1 - r*a)) * b - d * (1 - r * a) := by ring
        _ = 0 := by rw [wt]; linarith
    linarith [(mul_eq_zero.mp this).resolve_right hra.ne']
  have a13 : a < 1 / 3 := by nlinarith
  have b1 : b < 1 := by
    have : 0 < ρ * (1 - b) := by linarith
    have := pos_of_mul_pos_right this (by linarith)
    linarith
  have hab : a ≤ b := by rw [hb]; exact le_mul_of_one_le_left a0.le pw1.le
  have rb1 : 1 ≤ r * b := by
    rw [← ainv, hb, ← mul_assoc]; exact mul_le_mul_of_nonneg_right a5 a0.le
  have rb : 1 < r * b := by
    refine lt_of_le_of_ne rb1 fun h => ?_
    have m1 : (n - w) * (r * b - 1) = r * d - n + t := by linear_combination r * wd + wt
    rw [← h, sub_self, mul_zero] at m1
    have : 0 < η * n := by positivity
    linarith
  obtain ⟨bη, nw⟩ := par_low (by linarith) hη n0 w0 b1 rb wt wd h2
  have wn : w ≤ n := by
    have : 0 ≤ η * n / r := by positivity
    linarith
  have ηn : 0 < η * n := by positivity
  have hp : 1 + η ≤ ρ ^ (r-1) := by
    have h3 : r * b = (r * a) * ρ ^ (r-1) := by rw [hb]; ring
    have : (r * a) * ρ ^ (r-1) ≤ 1 * ρ ^ (r-1) := by gcongr
    linarith
  have rlo : 1 + c1 ≤ ρ := by
    have h3 : Real.log (1 + η) ≤ r * Real.log ρ := by
      calc _ ≤ Real.log (ρ ^ (r-1)) := Real.log_le_log (by linarith) hp
        _ = ((r - 1 : ℕ) : ℝ) * Real.log ρ := Real.log_pow _ _
        _ ≤ _ := by
          have := Real.log_pos hρ
          gcongr; omega
    rw [hc1, add_sub_cancel, ← Real.le_log_iff_exp_le (by linarith), div_le_iff₀ hr1]
    linarith
  have a1' : a * ρ ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at a1
  have rhi : ρ ≤ R := by
    refine le_of_mul_le_mul_right ?_ hη
    rw [hRη]
    exact par_high (by linarith) hη n0 w0 hρ a0 b1 (by linarith) a1' a2 wt wd h1
  have h4 : (r + η) * a ≤ 1 := by
    rw [← ainv]; exact mul_le_mul_of_nonneg_right (by linarith) a0.le
  have h5 : η / (r + η) ≤ 1 - r * a := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (1 - (r + η) * a) * r := mul_nonneg (by linarith) hr1.le
    linarith
  refine ⟨ρ, a, b, w, ⟨hr, hc0, ht, by linarith, ?_, ha, hb, ?_, by linarith, by linarith, ?_, wt, wd, ?_, ?_, ?_⟩⟩
  · refine rhi.trans ?_
    rw [le_div_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left k2 hR0.le
    have h3 : R * (1 / R / 2) = 1 / 2 := by field_simp
    linarith
  · refine k3.trans ?_
    rw [one_div]
    refine inv_le_of_inv_le₀ a0 (a4.trans ?_)
    gcongr
  · have h7 : (1 - b) * ρ ≤ (1 - b) * R := mul_le_mul_of_nonneg_left rhi (by linarith)
    have : 1 / R / 2 ≤ 1 - b := by
      rw [div_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  · have : c * w ≤ (1 - r * a) * w := mul_le_mul_of_nonneg_right (by linarith) w0.le
    linarith
  · refine le_trans ?_ nw
    calc c * n ≤ η / r * n := by gcongr
      _ = _ := by ring
  · have : c * n ≤ η * n := by gcongr
    linarith

namespace Par
variable {r : ℕ} {c : ℝ} {n t d : ℕ} {ρ a b w : ℝ} (P : Par r c n t d ρ a b w)
include P

theorem rho1 : 1 < ρ := by linarith [P.rlo, P.c0]
theorem r3' : (3:ℝ) ≤ r := by exact_mod_cast P.r3
theorem t1' : (1:ℝ) ≤ t := by exact_mod_cast P.t1
theorem a0 : 0 < a := lt_of_lt_of_le P.c0 P.alo
theorem top : 1 - a = ρ * (1 - b) := by
  rw [P.hb, P.ha]; exact pa_top (by have := P.r3; omega) P.rho1.le
theorem ratio : b * (1 - a) = ρ ^ r * (a * (1 - b)) := by
  rw [P.top, P.hb]
  have : ρ ^ r = ρ ^ (r-1) * ρ := by rw [← pow_succ]; congr 1; have := P.r3; omega
  rw [this]; ring
theorem c1 : c < 1 := by nlinarith [P.a0, P.ahi, P.r3']
theorem a13 : a ≤ 1 / 3 := by nlinarith [P.a0, P.ahi, P.r3', P.c0]
theorem ab : a < b := by nlinarith [P.ahi, P.blo, P.r3', P.c0]
theorem a1 : a ≤ 1 - c := by nlinarith [P.a0, P.ahi, P.r3', P.c0]
theorem bc : c ≤ b := by linarith [P.ab, P.alo]
theorem w0 : 0 < w := by
  have h := P.wt
  have : 0 < 1 - r * a := by linarith [P.ahi, P.c0]
  have := P.t1'
  by_contra hc; push Not at hc; nlinarith
theorem tw : t ≤ w := by
  rw [← P.wt]; nlinarith [P.w0, P.a0, P.r3', mul_pos P.w0 P.a0]
theorem wn : w < n := by
  have h1 := P.nw
  have h2 := P.w0
  have h3 := P.c0
  by_contra h; push Not at h
  have : (0:ℝ) ≤ n := by positivity
  have h4 : c * n = 0 := le_antisymm (by linarith) (by positivity)
  have : (n:ℝ) = 0 := (mul_eq_zero.mp h4).resolve_left h3.ne'
  linarith
theorem tn : (t:ℝ) ≤ n := P.tw.trans P.wn.le
theorem raw : r * (a * w) = w - t := by linear_combination -P.wt
/-- `ℓ = log ρ` -/
theorem l0 : 0 < Real.log ρ := Real.log_pos P.rho1
end Par

end LargeT
