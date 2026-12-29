module

public import Myers.ContinuumSlope
public import Myers.ContinuumMid

@[expose] public section

/-! Glue the inner polynomial for Z to the outer formula. The values
and slopes agree at the boundary in both parities. -/
noncomputable section
namespace Myers.K7.Limit
open Set Filter Topology

variable (o : Bool) (s : ℕ) (hs : 0 < s) {x y : ℝ}

def Z0 (x y : ℝ) := if rt s x + rt s y ≤ 2 then insideZ o s x y
  else U0 o s x + U0 o s y - D0 o s

theorem A0_eq (x y : ℝ) : A0 o s x y = U0 o s x - Z0 o s x y := by
  unfold A0 Z0;split <;> ring

theorem Z0_swap (x y : ℝ) : Z0 o s x y = Z0 o s y x := by
  unfold Z0 insideZ
  rw [add_comm (rt s x)]
  split_ifs <;> ring

theorem beta_diag {k : ℕ} (hk : 0 < k) (r : ℝ) (hr : 0 ≤ r) :
    betaArea k (k+1) r + betaArea k (k+1) (2-r) = total k (k+1) + 2*r^k*(2-r)^k := by
  let g := fun x => betaArea k (k+1) x + betaArea k (k+1) (2-x) - 2*x^k*(2-x)^k
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    have h1 := (hasDerivAt_id' x).const_sub 2
    have h2 := (beta_deriv k (k+1) (2-x)).comp x h1
    have h3 := (((hasDerivAt_id' x).pow k).const_mul 2).mul (h1.pow k)
    convert ((beta_deriv k (k+1) x).add h2).sub h3 using 1
    · rfl
    simp only [Pi.pow_apply,sub_sub_cancel]
    rw [pow_succ,pow_succ,show x^k=x^(k-1)*x by rw [← pow_succ,Nat.sub_add_cancel hk],
      show (2-x)^k=(2-x)^(k-1)*(2-x) by rw [← pow_succ,Nat.sub_add_cancel hk]]
    ring
  have h0 : g 0 = total k (k+1) := by simp [g,beta_zero hk,beta_two,zero_pow hk.ne']
  have hc : g r = g 0 := by
    rcases hr.eq_or_lt with rfl|hr
    · rfl
    obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hr
      (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn (fun x _ => hd x)
    simp only [sub_zero] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hr.ne')
  unfold g at hc h0
  linarith

include hs

theorem cross_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (he : rt s x+rt s y=2) :
    insideZ o s x y = U0 o s x + U0 o s y - D0 o s := by
  cases o with
  | false =>
    have h := area_cross hs hs hx hy he
    change x*y = area s s x + area s s y - total s s
    linarith
  | true =>
    unfold insideZ
    simp only [ite_true,he]
    change _ = area s (s+1) x + area s (s+1) y - total s (s+1)
    have e := beta_diag hs (rt s x) (rt_nonneg _ hx)
    rw [show 2-rt s x=rt s y by linarith,rt_pow hs hx,rt_pow hs hy] at e
    rw [area,area,min_eq_right (show rt s x ≤ 2 by linarith [rt_nonneg s hy]),
      min_eq_right (show rt s y ≤ 2 by linarith [rt_nonneg s hx])]
    linarith only [e]

theorem Z0_out (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 2 ≤ rt s x + rt s y) :
    Z0 o s x y = U0 o s x + U0 o s y - D0 o s := by
  unfold Z0;split
  next h => exact cross_eq o s hs hx hy (le_antisymm h he)
  rfl

theorem Z0_cont (hy : 0 ≤ y) : ContinuousOn (fun x => Z0 o s x y) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : Ici (0:ℝ) => if rt s x + rt s y ≤ 2 then insideZ o s x y
    else U0 o s x + U0 o s y - D0 o s)
  have hr := (continuous_rt s).comp (continuous_subtypeVal (p := fun x : ℝ => x ∈ Ici 0))
  apply Continuous.if_le
  · unfold insideZ
    split <;> fun_prop (disch := exact hr)
  · exact (((continuous_area _ _).comp continuous_subtypeVal).add continuous_const).sub continuous_const
  · exact hr.add continuous_const
  · exact continuous_const
  · exact fun x h => cross_eq o s hs x.property hy h

theorem inside_deriv (hx : 0 < x) (h : rt s x + rt s y ≤ 2) :
    HasDerivAt (fun z => insideZ o s z y) (sigma0 o s y x) x := by
  rw [sigma0,add_comm,ite_eq_left h]
  cases o with
  | false =>
    simpa using! (hasDerivAt_id' x).mul_const y
  | true =>
    obtain ⟨v,hv,he⟩ := root_deriv hs hx
    have hve : (s:ℝ)*x*v = rt s x := by
      calc
        _ = (s:ℝ)*rt s x^(s-1)*v*rt s x := by
          rw [mul_right_comm _ v,mul_assoc (s:ℝ) (rt s x^(s-1)),← pow_succ,Nat.sub_add_cancel hs,rt_pow hs hx.le]
        _ = _ := by rw [he,one_mul]
    convert ((hasDerivAt_id' x).mul_const y).mul
      (((hv.add_const (rt s y)).const_mul (s:ℝ)).const_sub (2*((s:ℝ)+1))) using 1
    · rfl
    simp only [ite_true]
    linear_combination y*hve

theorem Z0_deriv (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun z => Z0 o s z y) (sigma0 o s y x) x := by
  have hc : Continuous (fun z => rt s z + rt s y) := (continuous_rt s).add continuous_const
  have hd : HasDerivAt (fun z => U0 o s z + U0 o s y - D0 o s) (ell0 o s x) x :=
    ((area_deriv hs (show 0 < s+o.toNat by omega) hx).add_const _).sub_const _
  rcases lt_trichotomy (rt s x + rt s y) 2 with h|h|h
  · refine (inside_deriv o s hs hx h.le).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with u hu
    rw [Z0,ite_eq_left (le_of_lt hu)]
  · have hσ : sigma0 o s y x = ell0 o s x := by
      rw [sigma_contact o s hs hx.le hy,contact,radial,max_eq_right (by linarith [rt_nonneg s hy]),
        show 2-rt s x = rt s y by linarith]
      simp [support,ell0,grad,show 2-rt s x = rt s y by linarith,max_eq_right (rt_nonneg s hy)]
    rw [← hσ] at hd
    have hl : HasDerivWithinAt (fun z => Z0 o s z y) (sigma0 o s y x) (Icc 0 x) x := by
      refine (inside_deriv o s hs hx h.le).hasDerivWithinAt.congr_of_mem ?_ ⟨hx.le,le_rfl⟩
      intro z hz
      rw [Z0,ite_eq_left (by linarith [rt_mono s hz.1 hz.2] : rt s z + rt s y ≤ 2)]
    have hr : HasDerivWithinAt (fun z => Z0 o s z y) (sigma0 o s y x) (Ici x) x := by
      refine hd.hasDerivWithinAt.congr_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
      exact fun z hz => Z0_out o s hs (hx.le.trans hz) hy (by linarith [rt_mono s hx.le hz])
    apply (hl.union hr).hasDerivAt
    filter_upwards [lt_mem_nhds hx] with z hz
    rcases le_total z x with h'|h'
    · exact Or.inl ⟨hz.le,h'⟩
    exact Or.inr h'
  · rw [sigma0,add_comm,ite_eq_right (by linarith : ¬ rt s x + rt s y ≤ 2)]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with u hu
    rw [Z0,ite_eq_right (not_le.mpr hu)]

end Myers.K7.Limit
end
