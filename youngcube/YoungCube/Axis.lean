module
public import YoungCube.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section
noncomputable section
open Real Set Filter Topology
namespace YoungCube

private theorem linDeriv (a x : ℝ) : HasDerivAt (fun t => a * t) a x := by
  simpa using (hasDerivAt_id' x).const_mul a

private theorem ratio_mono {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    StrictMonoOn (fun t => sinh (a*t) / sinh (b*t)) (Ioi (0 : ℝ)) := by
  let H := fun t => a * cosh (a*t) * sinh (b*t) - b * sinh (a*t) * cosh (b*t)
  have Hd (t : ℝ) : HasDerivAt H ((a^2-b^2)*sinh (a*t)*sinh (b*t)) t := by
    dsimp [H]
    have A := linDeriv a t
    have C := linDeriv b t
    convert (((A.cosh.const_mul a).mul C.sinh).sub ((A.sinh.const_mul b).mul C.cosh)) using 1
    ring
  have Hm : StrictMonoOn H (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (Hd x).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(Hd t).deriv]
    have : 0 < a^2-b^2 := by nlinarith
    have ha := hb.trans hab
    positivity
  have rd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x => sinh (a*x) / sinh (b*x)) (H t / sinh (b*t)^2) t := by
    have h : 0 < sinh (b*t) := by positivity
    convert (linDeriv a t).sinh.div (linDeriv b t).sinh h.ne' using 1
    dsimp [H]
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (fun x h => (rd x h).continuousAt.continuousWithinAt)
  intro t ht
  rw [isOpen_Ioi.interior_eq, mem_Ioi] at ht
  rw [(rd t ht).deriv]
  have hp := Hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  rw [show H 0 = 0 by simp [H]] at hp
  positivity

private theorem crossing {a b : ℝ} (hab : b < a) (ha : a < 2*b) :
    ∃ t : ℝ, 0 < t ∧ sinh (a*t) = 2*sinh (b*t) := by
  let f := fun t => sinh (a*t) - 2*sinh (b*t)
  let u := log 2 / (a-b)
  have hu : 0 < u := div_pos (log_pos (by norm_num)) (sub_pos.mpr hab)
  have hfu : 0 < f u := by
    have eq : exp (a*u) = 2*exp (b*u) := by
      have he : (a-b)*u = log 2 := mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')
      rw [show a*u = log 2 + b*u by linarith, exp_add, exp_log (by norm_num : (0:ℝ) < 2)]
    dsimp [f]
    rw [sinh_eq, sinh_eq, eq]
    linarith [exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hab hu)), exp_pos (-(b*u))]
  have hd : HasDerivAt f (a-2*b) 0 := by
    simpa [f, Pi.sub_def] using (linDeriv a 0).sinh.sub ((linDeriv b 0).sinh.const_mul 2)
  have hev := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr ha))
  have hevent : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < u ∧ x⁻¹ • (f (0+x) - f 0) < 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu), hev]
      with x hx hxu hfx using ⟨hx, hxu, hfx⟩
  obtain ⟨x, hx, hxu, hfx⟩ := hevent.exists
  change 0 < x at hx
  have hn : f x < 0 := by
    rw [zero_add, show f 0 = 0 by simp [f], sub_zero, smul_eq_mul] at hfx
    exact Left.neg_of_mul_neg_right hfx (by positivity)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (le_of_lt hxu)
    (show ContinuousOn f (Icc x u) by unfold f; fun_prop) (show (0:ℝ) ∈ Icc (f x) (f u) from ⟨hn.le, hfu.le⟩)
  exact ⟨t, hx.trans_le ht.1, sub_eq_zero.mp he⟩

theorem root_exists_unique {s : ℝ} (hs : 1 < s) (hs' : s < 4 / 3) : ∃! t, Root s t := by
  have hb : 0 < 1-s/2 := by linarith
  have hab : 1-s/2 < s/2 := by linarith
  obtain ⟨t, ht⟩ : ∃ t, Root s t := crossing hab (by linarith)
  have he {x : ℝ} (hx : Root s x) : sinh (s/2*x) / sinh ((1-s/2)*x) = 2 :=
    (div_eq_iff (sinh_pos_iff.mpr (mul_pos hb hx.1)).ne').mpr hx.2
  exact ⟨t, ht, fun x hx => (ratio_mono hb hab).injOn hx.1 ht.1 ((he hx).trans (he ht).symm)⟩

theorem T_nonneg (s : ℝ) : 0 ≤ T s := by
  unfold T
  split
  next h => exact h.2.2.choose_spec.1.le
  exact le_rfl

private theorem axis_sign {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    (∀ x, 0 < x → x < T s → sinh (s/2*x) ≤ 2*sinh ((1-s/2)*x)) ∧
    (∀ x, T s < x → 2*sinh ((1-s/2)*x) ≤ sinh (s/2*x)) := by
  by_cases hc : s < 4 / 3
  · have h : 1 < s ∧ s < 4/3 ∧ ∃ t, Root s t := ⟨hs, hc, (root_exists_unique hs hc).exists⟩
    have hr : Root s (T s) := by rw [T, dite_eq_left h]; exact h.2.2.choose_spec
    have hb : 0 < 1-s/2 := by linarith
    have hrm := ratio_mono hb (show 1-s/2 < s/2 by linarith)
    have hp (x : ℝ) (hx : 0 < x) := sinh_pos_iff.mpr (mul_pos hb hx)
    have he := (div_eq_iff (hp _ hr.1).ne').mpr hr.2
    constructor
    · intro x hx hxt
      exact (div_le_iff₀ (hp _ hx)).mp ((hrm hx hr.1 hxt).le.trans_eq he)
    · intro x htx
      have hx := hr.1.trans htx
      exact (le_div_iff₀ (hp _ hx)).mp (he.symm.trans_le (hrm hr.1 hx htx).le)
  · have hz : T s = 0 := by
      rw [T, dite_eq_right (fun h => hc h.2.1)]
    rw [hz]
    refine ⟨fun x hx hx' => False.elim (hx.not_ge hx'.le), ?_⟩
    intro x hx
    let y := (1-s/2)*x
    have hy : 0 ≤ y := mul_nonneg (by linarith) hx.le
    have hy' : y+y ≤ s/2*x := by dsimp [y]; nlinarith
    refine le_trans ?_ (sinh_le_sinh.mpr hy')
    change 2*sinh y ≤ sinh (y+y)
    rw [sinh_add]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_cosh y) (sinh_nonneg_iff.mpr hy)]

private def axisLog (s x : ℝ) :=
  log (4*cosh x + 2) - (2/s)*log (2*cosh (s/2*x))

private theorem axis_deriv {s : ℝ} (hs : 1 < s) (x : ℝ) :
    HasDerivAt (axisLog s)
      ((2*sinh ((1-s/2)*x) - sinh (s/2*x)) / ((2*cosh x+1)*cosh (s/2*x))) x := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < 4*cosh x + 2 := by positivity
  have h2 : 0 < 2*cosh (s/2*x) := by positivity
  have h3 : 0 < 2*cosh x + 1 := by positivity
  have h4 := cosh_pos (s/2*x)
  have h := ((((hasDerivAt_cosh x).const_mul 4).add_const 2).log h1.ne').sub
    ((((linDeriv (s/2) x).cosh.const_mul 2).log h2.ne').const_mul (2/s))
  unfold axisLog
  convert h using 1
  rw [sub_mul, one_mul, sinh_sub]
  field_simp
  ring

theorem axis_le {s t : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) (ht : 0 ≤ t) :
    4 * Real.cosh t + 2 ≤ B s * D s t := by
  obtain ⟨hl, hr⟩ := axis_sign hs hs2
  have hd := axis_deriv hs
  have hdiff : Differentiable ℝ (axisLog s) := fun x => (hd x).differentiableAt
  have hm : axisLog s t ≤ axisLog s (T s) := by
    rcases le_total t (T s) with h|h
    · have hm : MonotoneOn (axisLog s) (Icc 0 (T s)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn hdiff.differentiableOn
        intro x hx
        rw [interior_Icc, mem_Ioo] at hx
        rw [(hd x).deriv]
        exact div_nonneg (sub_nonneg.mpr (hl x hx.1 hx.2)) (by positivity)
      exact hm ⟨ht, h⟩ ⟨T_nonneg s, le_rfl⟩ h
    · have hm : AntitoneOn (axisLog s) (Ici (T s)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
        intro x hx
        rw [interior_Ici, mem_Ioi] at hx
        rw [(hd x).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr x hx)) (by positivity)
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have dpos (x : ℝ) : 0 < D s x := by unfold D; positivity
  have apos (x : ℝ) : 0 < 4*cosh x + 2 := by positivity
  have he (x : ℝ) : log ((4*cosh x + 2)/D s x) = axisLog s x := by
    rw [log_div (apos x).ne' (dpos x).ne', D, log_rpow (by positivity)]
    rfl
  apply (div_le_iff₀ (dpos t)).mp
  unfold B
  apply (log_le_log_iff (div_pos (apos t) (dpos t)) (div_pos (apos _) (dpos _))).mp
  rwa [he, he]

end YoungCube
