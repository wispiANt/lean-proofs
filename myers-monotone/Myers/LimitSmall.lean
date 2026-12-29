module

public import Myers.LimitSmallStrip
public import Myers.LimitTransfer
public import Myers.LimitRectBounds

@[expose] public section

namespace Myers.K7.Limit

private theorem low_from_bounds (o : Bool) (s h : ℕ) (hs : 2 ≤ s)
    (H : Bounds o s h) (j : ℕ) (x : ℚ)
    (hr : 0 ≤ Small.witness o s j) (ht : Small.witness o s j ≤ 2)
    (hx : Small.witness o s j ^ s ≤ x) : Small.Low o s h j x := by
  let r := Small.witness o s j
  have hx0 := Small.X_pos o s h
  have hy0 := Small.Y_pos o s h
  have hx' : (0:ℝ) < X o s h := by exact_mod_cast hx0
  have hy' : (0:ℝ) < Y o s h := by exact_mod_cast hy0
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have hn : 0 ≤ X o s h * r^s := mul_nonneg hx0.le (pow_nonneg hr _)
  have he := H.lower _ hn
  have hb : normX o s h (X o s h * r^s) = (r:ℝ)^s := by
    rw [normX]
    push_cast
    field_simp
  rw [hb,U0,area,rt,Real.pow_rpow_inv_natCast hr' (by omega),
      min_eq_right (by exact_mod_cast ht),← Rect.qArea_eq,nMin,Rect.error_ok,
      areaScale,le_div_iff₀ (by positivity),mul_comm _ ((X o s h:ℝ)*Y o s h)] at he
  refine le_trans ?_ ((props o s h).U_mono _ _ hn (mul_le_mul_of_nonneg_left hx hx0.le))
  rw [Small.lower,Rect.lowerU,Small.n]
  exact_mod_cast he

/-- L1 and L2 in the endpoint tests, including both boundaries. -/
theorem small (o : Bool) (s h : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h) (H : Bounds o s h) {a b : ℚ} (hb : 1 ≤ b) (ha : b ≤ a)
    (he : a ≤ X o s h * alpha o s ∨ b ≤ X o s h * beta o s ∧
      a ≤ X o s h * (kappa o s + beta o s)) : Good o s h a b := by
  have hv := Small.verify o s hs hs'
  obtain ⟨ha0,ha2,hax,hb0,hb2,hbx,_⟩ := Small.verify o s hs hs'
  by_cases hl : a ≤ X o s h * alpha o s
  · exact Small.origin hs hs' hh hv (low_from_bounds o s h hs H 0 _ ha0 ha2 hax) hb ha hl
  obtain ⟨hb',ha'⟩ := he.resolve_left hl
  exact Small.strip hs hh hv (low_from_bounds o s h hs H 1 _ hb0 hb2 hbx)
    hb ha hb' (le_of_not_ge hl) ha'

end Myers.K7.Limit
