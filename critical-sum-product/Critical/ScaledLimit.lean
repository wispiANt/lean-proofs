module
public import Critical.RowError
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology EF Critical.Corr
namespace Critical.Lattice
variable {l : ℕ → ℕ} {f : ℕ → ℝ} {y d : ℝ}

/-- First order change on the inverse square root scale. -/
def First (l : ℕ → ℕ) (f : ℕ → ℝ) (y d : ℝ) :=
  Tendsto (fun n => √(l n)*(f n-y)) atTop (𝓝 d)

theorem First.limit (h : First l f y d) (hl : Tendsto l atTop atTop) :
    Tendsto f atTop (𝓝 y) := by
  unfold First at h
  have u := (h.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hl))).add_const y
  rw [zero_add] at u
  apply u.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : √(l n) ≠ 0),sub_add_cancel]

theorem First.chain (h : First l f y d) (hl : Tendsto l atTop atTop)
    {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a y) :
    First l (fun n => g (f n)) (g y) (d*a) := by
  have v := (continuousAt_dslope_same.mpr hg.differentiableAt).tendsto.comp (h.limit hl)
  rw [dslope_same,hg.deriv] at v
  unfold First at *
  apply (h.mul v).congr'
  filter_upwards with n
  simp only [Function.comp_apply,mul_assoc,← smul_eq_mul (f n-y),sub_smul_dslope]

theorem cap_first {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (hl : Tendsto l atTop atTop)
    (a : ℕ → ℤ) (c b : ℝ) (h : Tendsto (fun n => (a n:ℝ)-base q c (l n)) atTop (𝓝 b)) :
    First l (fun n => μ q (cutoff (l n) (a n))) (Φ (c/σ q))
      (φ (c/σ q)/σ q*(Edge.K q (c/σ q)+b)) := by
  let s := fun n => (a n:ℝ)-base q c (l n)
  let x := fun n => c+Corr.step (l n)*s n
  have t : Tendsto x atTop (𝓝 c) := by
    simpa only [zero_mul,add_zero] using! ((step_zero.comp hl).mul h).const_add c
  have u : ∀ᶠ n in atTop, (a n:ℝ) ∈ Set.Icc (0:ℝ) (l n) := by
    have v : Tendsto (fun n => σ q*√(l n)) atTop atTop :=
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hl)).const_mul_atTop (sigma_pos hq)
    filter_upwards [hl.eventually (eventually_gt_atTop 0),
      (t.div_const (σ q)).abs.eventually (gt_mem_nhds (lt_add_one _)),
      v.eventually (eventually_gt_atTop (|c/σ q|+1))] with n hn j k
    have w := Edge.central hq hn (j.trans k)
    have z := sigma_pos hq
    rw [show (l n:ℝ)*q+σ q*√(l n)*(x n/σ q) = (a n:ℝ) by
      unfold x Corr.step s base; field_simp; ring] at w
    exact ⟨w.hu,w.hv.le⟩
  let f := fun n => μ q (cutoff (l n) (a n))
  have e : ∀ᶠ n in atTop, f n = F (l n) q (a n) ∧ 0 < f n := by
    filter_upwards [u] with n hn
    have i : 0 ≤ a n := by exact_mod_cast hn.1
    have j : (a n).toNat ≤ l n := by
      have : a n ≤ l n := by exact_mod_cast hn.2
      omega
    have w : f n = F (l n) q (a n) := by
      unfold f
      rw [← Int.toNat_of_nonneg i,Int.cast_natCast,cutoff_eq,mass_ball hq j]
    exact ⟨w,w.symm ▸ Finite.F_pos hn hq⟩
  obtain ⟨C,_,w⟩ := bounded_error hq c (|b|+1)
  have z : Tendsto (fun n => Corr.step (l n)*err q c (l n) (s n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have o := (step_zero.comp hl).mul_const C
    rw [zero_mul] at o
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds o
    · exact Eventually.of_forall fun _ => norm_nonneg _
    filter_upwards [hl.eventually w,h.abs.eventually (gt_mem_nhds (lt_add_one _)),
      hl.eventually (eventually_gt_atTop 0)] with n m r hn
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (step_spec hn).1]
    exact mul_le_mul_of_nonneg_left (m _ r.le) (step_spec hn).1.le
  have g' : First l (fun n => log (f n)) (g q c) (adj q c + rate q c*b) := by
    have m := z.add ((h.const_mul (rate q c)).const_add (adj q c))
    rw [zero_add] at m
    apply m.congr'
    filter_upwards [e,hl.eventually (eventually_gt_atTop 0)] with n en hn
    change Corr.step (l n)*err q c (l n) (s n)+(adj q c + rate q c*s n) = _
    rw [err,model,en.1,show base q c (l n)+s n = a n by unfold s; ring,
      ← mul_assoc,show Corr.step (l n)*(l n:ℝ) = √(l n) by rw [mul_comm,Corr.step,mul_one_div,div_sqrt]]
    have y : √(l n)*Corr.step (l n) = 1 := by unfold Corr.step; field_simp
    linarith only [congrArg (fun x => x*(adj q c+rate q c*s n)) y]
  have m := g'.chain hl (hasDerivAt_exp _)
  have y' := (Phi_mem (c/σ q)).1
  rw [g,exp_log y',show (adj q c+rate q c*b)*Φ (c/σ q)=
    φ (c/σ q)/σ q*(Edge.K q (c/σ q)+b) by unfold adj rate; field_simp] at m
  apply Tendsto.congr' _ m
  filter_upwards [e] with n en
  rw [exp_log en.2]
end Critical.Lattice
