module

public import Myers.ContinuumCalc
public import Myers.ContinuumDual

@[expose] public section

/-! Symmetric differences bound the area of a strip from below by the
midpoint rule. The dual estimate uses a tangent at the complementary radius. -/
noncomputable section
namespace Myers.K7.Limit
open Set

theorem grad_mid {s : ℕ} (hs : 0 < s) (t : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * grad s t ((a+b)/2) ≤ grad s t a + grad s t b := by
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  have hhs : (s:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  have hc := (Real.concaveOn_rpow (by positivity) hhs).2
    (show a ∈ Ici 0 from ha) (show b ∈ Ici 0 from hb) hh hh (by norm_num)
  simp only [smul_eq_mul,show 1/2*a+1/2*b=(a+b)/2 by ring] at hc
  change 1/2*rt s a+1/2*rt s b ≤ rt s ((a+b)/2) at hc
  let u := max 0 (2-rt s a)
  let v := max 0 (2-rt s b)
  have hu : (0:ℝ) ≤ u := le_max_left _ _
  have hv : (0:ℝ) ≤ v := le_max_left _ _
  have he : max 0 (2-rt s ((a+b)/2)) ≤ 1/2*u+1/2*v := by
    refine max_le (by positivity) ?_
    linarith only [hc,show 2-rt s a ≤ u from le_max_right _ _,show 2-rt s b ≤ v from le_max_right _ _]
  have hp := (convexOn_pow (𝕜 := ℝ) t).2
    (show u ∈ Ici 0 from hu) (show v ∈ Ici 0 from hv) hh hh (by norm_num)
  simp only [smul_eq_mul] at hp
  change 2 * max 0 (2-rt s ((a+b)/2)) ^ t ≤ u^t+v^t
  linarith only [hp,pow_le_pow_left₀ (le_max_left _ _) he t]

/-- Symmetric differences give Jensen's midpoint bound without integrals. -/
theorem area_mid {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {a b : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) :
    (b-a)*grad s t ((a+b)/2) ≤ area s t b - area s t a := by
  rcases hb.eq_or_lt with rfl|hb
  · simp
  let m := (a+b)/2
  let d := (b-a)/2
  let f := fun x => area s t (m+x) - area s t (m-x)
  have hc : Continuous f := ((continuous_area s t).comp (continuous_const.add continuous_id')).sub
    ((continuous_area s t).comp (continuous_const.sub continuous_id'))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 d) :
      HasDerivAt f (grad s t (m+x) + grad s t (m-x)) x := by
    obtain ⟨hx,hx'⟩ := hx
    unfold d at hx'
    have h1 := (area_deriv hs ht (show 0 < m+x by unfold m;linarith)).comp x
      ((hasDerivAt_id' x).const_add m)
    have h2 := (area_deriv hs ht (show 0 < m-x by unfold m;linarith)).comp x
      ((hasDerivAt_id' x).const_sub m)
    convert h1.sub h2 using 1
    · rfl
    ring
  have dp : 0 < d := by unfold d;linarith
  obtain ⟨c,⟨h₀,h₁⟩,he⟩ := exists_hasDerivAt_eq_slope f _ dp hc.continuousOn hd
  have ha' : 0 ≤ m-c := by unfold m;unfold d at h₁;linarith
  have hb' : 0 ≤ m+c := by unfold m;linarith
  have hg := grad_mid hs t hb' ha'
  rw [show (m+c+(m-c))/2=m by ring,he,sub_zero] at hg
  have hh := (le_div_iff₀ dp).mp hg
  simp only [f,add_zero,sub_zero,sub_self,show m+d=b by unfold m d;ring,
    show m-d=a by unfold m d;ring] at hh
  unfold m d at hh
  linarith only [hh]

theorem area_le_total {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x : ℝ}
    (hx : 0 ≤ x) : area s t x ≤ total s t := by
  by_cases h : x ≤ 2^s
  · exact (area_mono hs ht hx h).trans_eq (area_top (pow_rt hs (by norm_num)).ge)
  · have he := rt_mono s (by positivity) (le_of_not_ge h)
    rw [pow_rt hs (by norm_num)] at he
    exact (area_top he).le

theorem area_dual {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    area s t x + area t s y ≤ total s t + x*y := by
  rcases le_total (rt s x) 2 with h|h
  · let a := (2-rt s x)^t
    have ha : 0 ≤ a := pow_nonneg (by linarith) _
    have e : rt t a = 2-rt s x := pow_rt ht (by linarith)
    have h1 := area_cross hs ht hx ha (by linarith)
    have h2 := area_tan ht hs ha hy
    rw [grad,e,sub_sub_cancel,max_eq_right (rt_nonneg _ hx),rt_pow hs hx] at h2
    linarith only [h1,h2]
  · rw [area_top h]
    have hb := area_tan ht hs (x:=0) le_rfl hy
    rw [area_zero ht,grad,rt_zero ht] at hb
    norm_num at hb
    have he := pow_le_pow_left₀ (by norm_num) h s
    rw [rt_pow hs hx] at he
    linarith only [hb,mul_le_mul_of_nonneg_right he hy]

end Myers.K7.Limit
end
