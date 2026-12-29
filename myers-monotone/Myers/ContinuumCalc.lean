module

public import Myers.ContinuumBeta

@[expose] public section

/-! The clamped polynomial has matching derivatives at radius 2. Using
the identity rt(x)^s = x avoids manipulating fractional powers in its
chain rule. The endpoint x = 0 needs continuity only. -/
noncomputable section
namespace Myers.K7.Limit
open Set Filter Topology

theorem beta_clamp (s t : ℕ) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun u => betaArea s t (min 2 u))
      ((s:ℝ)*r^(s-1)*(max 0 (2-r))^t) r := by
  rcases lt_trichotomy r 2 with h|rfl|h
  · rw [max_eq_right (by linarith)]
    refine (beta_deriv s t r).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with u hu
    rw [min_eq_right (le_of_lt hu)]
  · have h₁ : HasDerivWithinAt (fun u => betaArea s t (min 2 u)) 0 (Iic 2) 2 := by
      have hh := beta_deriv s t 2
      simp only [sub_self, zero_pow ht.ne', mul_zero] at hh
      exact hh.hasDerivWithinAt.congr (fun u hu => by rw [min_eq_right hu]) (by simp)
    have h₂ : HasDerivWithinAt (fun u => betaArea s t (min 2 u)) 0 (Ici 2) 2 := by
      exact (hasDerivAt_const (2:ℝ) (betaArea s t 2)).hasDerivWithinAt.congr
        (fun u hu => by rw [min_eq_left hu]) (by simp)
    have hh := h₁.union h₂
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hh
    simpa [zero_pow ht.ne'] using hh
  · rw [max_eq_left (by linarith),zero_pow ht.ne',mul_zero]
    refine (hasDerivAt_const r (betaArea s t 2)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with u hu
    rw [min_eq_left (le_of_lt hu)]

theorem continuous_rt (s : ℕ) : Continuous (rt s) :=
  Real.continuous_rpow_const (by positivity)

theorem continuous_area (s t : ℕ) : Continuous (area s t) :=
  (continuous_iff_continuousAt.mpr fun x => (beta_deriv s t x).continuousAt).comp
    (continuous_const.min (continuous_rt s))

theorem root_deriv {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    ∃ v, HasDerivAt (rt s) v x ∧ (s:ℝ) * (rt s x)^(s-1) * v = 1 := by
  have hd := (hasDerivAt_id' x).rpow_const (p := (s:ℝ)⁻¹) (Or.inl hx.ne')
  refine ⟨_,hd,?_⟩
  have h := (hd.pow s).congr_of_eventuallyEq (f₁ := fun x => x) (by
    filter_upwards [lt_mem_nhds hx] with u hu
    exact (rt_pow hs hu.le).symm)
  exact h.unique (hasDerivAt_id' x)

theorem area_deriv {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (area s t) (grad s t x) x := by
  obtain ⟨v,hv,he⟩ := root_deriv hs hx
  convert (beta_clamp s t ht (rt s x)).comp x hv using 1
  · rfl
  unfold grad
  linear_combination -(max 0 (2-rt s x))^t * he

theorem grad_anti (s t : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    grad s t y ≤ grad s t x :=
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left (rt_mono s hx hxy) _)) _

theorem area_zero {s : ℕ} (hs : 0 < s) (t : ℕ) : area s t 0 = 0 := by
  simp [area,rt_zero hs,beta_zero hs]

theorem area_top {s t : ℕ} {x : ℝ} (hx : 2 ≤ rt s x) : area s t x = total s t := by
  rw [area,min_eq_left hx,beta_two]

theorem area_mvt {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ c ∈ Ioo x y, area s t y - area s t x = grad s t c*(y-x) := by
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope _ (grad s t) hxy (continuous_area s t).continuousOn
    (fun z hz => area_deriv hs ht (hx.trans_lt hz.1))
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hxy).ne').mp h).symm⟩

theorem area_mono {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : area s t x ≤ area s t y := by
  rcases hxy.eq_or_lt with rfl|hy
  · exact le_rfl
  obtain ⟨c,_,e⟩ := area_mvt hs ht hx hy
  rw [← sub_nonneg,e]
  exact mul_nonneg (pow_nonneg (le_max_left _ _) _) (by linarith)

theorem area_tan {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    area s t y ≤ area s t x + grad s t x * (y-x) := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨c,hc,e⟩ := area_mvt hs ht hx h
    linarith only [e,mul_le_mul_of_nonneg_right (grad_anti s t hx hc.1.le) (sub_pos.mpr h).le]
  · simp
  · obtain ⟨c,hc,e⟩ := area_mvt hs ht hy h
    linarith only [e,mul_le_mul_of_nonneg_right (grad_anti s t (hy.trans hc.1.le) hc.2.le)
      (sub_pos.mpr h).le]

end Myers.K7.Limit
end
