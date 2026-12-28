module

public import ClockScale

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory intervalIntegral
noncomputable section
namespace AllColours.Large

structure Parameters (r : ℕ) (a b L : ℝ) extends Split a b where
  size : 32 ≤ L
  sq : L^2 = r

variable {r : ℕ} {a b L p : ℝ}

def flatH (E v : ℝ) := max E v
def stepH (E v : ℝ) : ℝ := if v < E then 0 else 1
def B (r : ℕ) (a b L p : ℝ) := scale r a b p / flatH (edge r a b L) p ^ (r-1)
def growth (r : ℕ) (a b L p : ℝ) :=
  speed r a b p - (↑(r-1:ℕ):ℝ)*stepH (edge r a b L) p

lemma flatH_der (E p : ℝ) : HasDerivWithinAt (flatH E) (stepH E p) (Ioi p) p := by
  unfold stepH
  split
  next h =>
    refine (hasDerivWithinAt_const p (Ioi p) E).congr_of_eventuallyEq ?_ (max_eq_left h.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with v hv
    exact max_eq_left (le_of_lt hv)
  next h =>
    refine (hasDerivAt_id' p).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (max_eq_right (le_of_not_gt h))
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact max_eq_right ((le_of_not_gt h).trans (le_of_lt hv))

lemma flat_power_der (E p : ℝ) (hp : 0 < p) (n : ℕ) :
    HasDerivWithinAt (fun x => flatH E x ^ n)
      (n * stepH E p * flatH E p^n / p) (Ioi p) p := by
  refine ((flatH_der E p).pow n).congr_deriv ?_
  by_cases h : p < E
  · simp [stepH,h]
  simp only [stepH,ite_eq_right h,flatH,max_eq_right (le_of_not_gt h)]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; field_simp

namespace Parameters
variable (P : Parameters r a b L)
include P

lemma rank : 1024 ≤ r := by
  exact_mod_cast (show (1024:ℝ) ≤ r by nlinarith [P.size,P.sq])

lemma ae : a ≤ edge r a b L := by
  have := P.hb
  have : 0 < L := by linarith [P.size]
  exact le_add_of_nonneg_right (by positivity)

lemma ep : 0 < edge r a b L := P.ha.trans_le P.ae

lemma hp_pos (v : ℝ) : 0 < flatH (edge r a b L) v := P.ep.trans_le (le_max_left _ _)

lemma bc : ContinuousOn (B r a b L) (Ico 0 1) :=
  (P.toSplit.scale_cont r).div ((show Continuous (flatH (edge r a b L)) by unfold flatH; fun_prop).continuousOn.pow (r-1))
    (fun v _ => pow_ne_zero _ (P.hp_pos v).ne')

lemma bp (hp : p ∈ Ioo (0:ℝ) 1) : 0 < B r a b L p :=
  div_pos (P.toSplit.scale_pos r hp) (pow_pos (P.hp_pos p) _)

lemma bz : B r a b L 0 = 0 := by
  have := P.rank
  simp [B,scale,P.ha,zero_pow (by omega : r ≠ 0)]

lemma gp (hp : p ∈ Ioo (0:ℝ) 1) : 0 < growth r a b L p := by
  have hr := P.rank
  have hr' : 0 < (r:ℝ) := by positivity
  have hq := sub_pos.mpr hp.2
  have hn := (P.toSplit.coeff_bounds r hp).1
  have h0 := hp.1
  unfold growth speed stepH
  dsimp only
  by_cases h : p < edge r a b L
  · rw [ite_eq_left h,mul_zero,sub_zero]
    split
    · positivity
    next h' =>
      have hh := P.toSplit.coeff_lower r hp (le_of_not_gt h')
      have ht := zero_lt_one.trans_le (P.toSplit.tilt_ge r hp (le_of_not_gt h'))
      have := P.hb
      exact div_pos (lt_of_lt_of_le (by positivity) hh) hq
  · have he := le_of_not_gt h
    rw [ite_eq_right h,ite_eq_right (not_lt.mpr (P.ae.trans he)),mul_one,sub_pos,lt_div_iff₀ hq]
    have ht := mul_pos (div_pos P.ha P.hb) (show 0 < L by linarith [P.size])
    linarith only [P.toSplit.high_slope P.size P.sq hp he,ht]

lemma bd (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (B r a b L) (B r a b L p * growth r a b L p / p) (Ioi p) p := by
  have hr := P.rank
  have hh := P.hp_pos p
  have hv := hp.1
  refine ((P.toSplit.scale_der (by omega : 1 ≤ r) hp).div
    (flat_power_der (edge r a b L) p hp.1 (r-1)) (pow_ne_zero _ hh.ne')).congr_deriv ?_
  unfold B growth
  field_simp

-- Right derivative argument from ClockData.
lemma bm : StrictMonoOn (B r a b L) (Ico 0 1) := by
  intro x hx y hy hxy
  have sub : Ioo x y ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx.1 hy.2.le
  have hc := P.bc.mono (show Icc x y ⊆ Ico (0:ℝ) 1 from
    fun _ hv => ⟨hx.1.trans hv.1,hv.2.trans_lt hy.2⟩)
  have hd := fun v (hv : v ∈ Ioo x y) => P.bd (sub hv)
  have hn := fun v (hv : v ∈ Ioo x y) =>
    div_pos (mul_pos (P.bp (sub hv)) (P.gp (sub hv))) (sub hv).1
  have hi := integrableOn_deriv_right_of_nonneg hc hd (fun v hv => (hn v hv).le)
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mpr hi
  have h := intervalIntegral_pos_of_pos_on he hn hxy
  rw [integral_eq_sub_of_hasDeriv_right_of_le hxy.le hc hd he] at h
  exact sub_pos.mp h

def clock : Clock r where
  h := flatH (edge r a b L)
  B := B r a b L
  τ := budget r a b
  hc := by unfold flatH; fun_prop
  bc := P.bc
  hm := fun _ _ _ _ h => max_le_max le_rfl h
  bm := P.bm
  h0 := P.hp_pos _
  h1 := max_eq_right ((P.toSplit.endpoint P.size P.sq).trans (by norm_num))
  b0 := P.bz
  above := fun _ _ => le_max_right _ _
  budget := fun _ hv => (P.toSplit.budget_spec r hv).1
  scale := fun _ hv => by rw [B,P.toSplit.scale_eq r hv,div_div]

end Parameters
end AllColours.Large
