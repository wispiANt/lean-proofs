module

public import Myers.ContinuumBeta

@[expose] public section

/-! Duality for complementary radii, proved by differentiating both sides. -/
noncomputable section
namespace Myers.K7.Limit

theorem beta_dual {s t : ℕ} (hs : 0 < s) (_ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    betaArea s t r + betaArea t s (2-r) = total s t + r^s*(2-r)^t := by
  let g := fun x => betaArea s t x + betaArea t s (2-x) - x^s*(2-x)^t
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    have h1 := (hasDerivAt_id' x).const_sub 2
    have h2 := (beta_deriv t s (2-x)).comp x h1
    have h3 := ((hasDerivAt_id' x).pow s).mul (h1.pow t)
    convert ((beta_deriv s t x).add h2).sub h3 using 1
    · rfl
    simp only [Pi.pow_apply,sub_sub_cancel]
    ring
  have h0 : g 0 = total s t := by
    simp [g,beta_zero hs,beta_two,total_swap t s,zero_pow hs.ne']
  have hc : g r = g 0 := by
    rcases hr.eq_or_lt with rfl|hr
    · rfl
    obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hr
      (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn (fun x _ => hd x)
    simp only [sub_zero] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hr.ne')
  unfold g at hc h0
  linarith

theorem area_cross {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : rt s x + rt t y = 2) :
    area s t x + area t s y = total s t + x*y := by
  have rx := rt_nonneg s hx
  have ry := rt_nonneg t hy
  have e := beta_dual hs ht (rt s x) rx
  rw [show 2-rt s x=rt t y by linarith,rt_pow hs hx,rt_pow ht hy] at e
  rwa [area,area,min_eq_right (show rt s x ≤ 2 by linarith),
    min_eq_right (show rt t y ≤ 2 by linarith)]

end Myers.K7.Limit
end
