module

public import Myers.LimitSmallOrigin

@[expose] public section

namespace Myers.K7.Limit.Small
open Myers.Rect

/-! Rational chords suffice for L2. Interpolate first the lower root,
then the power in the slope bound. -/
private theorem mix_le {t a b c d : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hb ht)

private theorem mix_pow {t x y : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (mix t x y)^k ≤ mix t (x^k) (y^k) := by
  induction k with
  | zero => simp [mix]
  | succ k ih =>
    have hm : 0 ≤ mix t x y := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx) (mul_nonneg ht hy)
    rw [pow_succ,pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih hm).trans ?_
    have h1 : 0 ≤ (x-y)*(x^k-y^k) := by
      rcases le_total x y with he|he
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx he _))
      exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (pow_le_pow_left₀ hy he _))
    unfold mix
    linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) h1]

variable {o : Bool} {s h : ℕ}
theorem grad_bound (hv : valid o s) {x : ℚ}
    (hx : alpha o s ≤ x) (hx' : x ≤ kappa o s+beta o s) :
    ∃ r : ℚ, r^s ≤ x ∧ beta o s * (Rect.plus o s (n o s) r + 2*bar o s*x) ≤ lower o s 1 := by
  let a := alpha o s
  let b := kappa o s + beta o s
  have hab : a < b := alpha_lt _ _
  let t := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hab.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by unfold a b; linarith)
  have he : mix t (alpha o s) (kappa o s+beta o s) = x := by
    change mix ((x-a)/(b-a)) a b = x
    have := sub_pos.mpr hab
    unfold mix
    field_simp
    ring
  obtain ⟨hr,hr',hra,_,_,_,hq,hq',hqb,_,_,_,h1,h2⟩ := hv
  let r := witness o s 0
  let q := witness o s 2
  refine ⟨mix t r q,(mix_pow ht ht' hr hq s).trans ((mix_le ht ht' hra hqb).trans he.le),?_⟩
  have hn : 0 < n o s := N_pos _ _ _
  have e : Rect.plus o s (n o s) (mix t r q) ≤ mix t (grad o s 0) (grad o s 2) := by
    let u := 1 / n o s
    have hu : 0 ≤ u := by unfold u; positivity
    have er : 0 ≤ 2-r+u := add_nonneg (sub_nonneg.mpr hr') hu
    have eq : 0 ≤ 2-q+u := add_nonneg (sub_nonneg.mpr hq') hu
    have em : 0 ≤ 2-mix t r q+u := by
      have hh : mix t r q ≤ 2 := (mix_le ht ht' hr' hq').trans (le_of_eq (by unfold mix; ring))
      linarith
    change max 0 (2-mix t r q+u) ^ (s+o.toNat) ≤
      mix t (max 0 (2-r+u) ^ (s+o.toNat)) (max 0 (2-q+u) ^ (s+o.toNat))
    rw [max_eq_right em,max_eq_right er,max_eq_right eq,
      show 2-mix t r q+u = mix t (2-r+u) (2-q+u) by unfold mix; ring]
    exact mix_pow ht ht' er eq _
  have e1 := mul_le_mul_of_nonneg_left e (beta_pos o s).le
  have e2 := congrArg (fun x => beta o s * (2*bar o s*x)) he
  unfold mix at e1 e2 ⊢
  linarith only [e1,e2,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left h2 ht]

theorem strip (hs : 2 ≤ s) (hh : cutoff o s - s ≤ h) (hv : valid o s)
    (hl : Low o s h 1 (beta o s)) {a b : ℚ} (hb : 1 ≤ b) (ha : b ≤ a)
    (hb' : b ≤ X o s h * beta o s) (ha1 : X o s h * alpha o s ≤ a)
    (ha2 : a ≤ X o s h * (kappa o s + beta o s)) : Good o s h a b := by
  have hx := X_pos o s h
  have hy := Y_pos o s h
  have hp := beta_pos o s
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have h0 := props o s h
  obtain ⟨r,hr,he⟩ := grad_bound hv (x:=a/X o s h)
    ((le_div_iff₀ hx).mpr (by linarith)) ((div_le_iff₀ hx).mpr (by linarith))
  have hslope := slope_upper hs hh hr
  rw [mul_div_cancel₀ _ hx.ne'] at hslope
  let c := X o s h * beta o s
  have hc : 0 < c := mul_pos hx hp
  have he' : c*slope o s h a + 2*beta o s*bar o s*Y o s h*a ≤ U o s h c := by
    have := mul_le_mul_of_nonneg_left he (mul_pos hx hy).le
    rw [show X o s h * Y o s h * (beta o s *
        (Rect.plus o s (n o s) r + 2*bar o s*(a/X o s h))) =
        c * (Y o s h * Rect.plus o s (n o s) r) + 2*beta o s*bar o s*Y o s h*a by
      unfold c; field_simp] at this
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hslope hc.le) _).trans (this.trans hl)
  have hu := h0.U_chord 0 c (b/c) le_rfl hc.le (div_nonneg hb0 hc.le) ((div_le_one hc).mpr hb')
  simp only [mix,mul_zero,zero_add,div_mul_cancel₀ b hc.ne',h0.U_zero] at hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hu
  have hs' : b*slope o s h a + 2*Z o s h a b ≤ U o s h b := by
    apply le_of_mul_le_mul_left _ hc
    have hz := mul_le_mul_of_nonneg_left (z_upper o s h ha0 hb0) hp.le
    have hh' := mul_le_mul_of_nonneg_left he' hb0
    unfold c at *
    linarith only [hz,hu,hh']
  refine ⟨0,le_rfl,hb0,ha0,?_⟩
  rw [F,h0.U_zero,sub_zero,sub_zero,A,A,Z_symm o s h b]
  linarith [h0.U_tan a (a+b) ha0 (add_nonneg ha0 hb0)]

end Myers.K7.Limit.Small
