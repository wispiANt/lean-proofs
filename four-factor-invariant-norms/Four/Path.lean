module

public import Four.Relative
public import UI4.Restore
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace UI4.Path
noncomputable section
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
local notation "M" => Mat d ℂ

def height (t : ℝ) := Real.sqrt (Real.sqrt t)
def ratio (x t : ℝ) := if x = 0 then 1 else min 1 (Real.sqrt (height t) / Real.sqrt x)

lemma height_pow {t : ℝ} (ht : 0 ≤ t) : height t ^ 4 = t := by
  rw [height,show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt ht]

lemma height_pos {t : ℝ} (ht : 0 < t) : 0 < height t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht)

lemma above {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    t < x^4 ↔ height t < x := by
  conv_lhs => lhs; rw [← height_pow ht]
  exact pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) hx (by decide)

lemma ratio_low {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ height t) : ratio x t = 1 := by
  unfold ratio
  split
  · rfl
  · rename_i g
    apply min_eq_left
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm g))),one_mul]
    exact Real.sqrt_le_sqrt h

lemma ratio_high {x t : ℝ} (h : height t < x) :
    ratio x t = Real.sqrt (height t) / Real.sqrt x := by
  have z := lt_of_le_of_lt (show 0 ≤ height t from Real.sqrt_nonneg _) h
  rw [ratio,ite_eq_right z.ne',min_eq_right]
  exact div_le_one_of_le₀ (Real.sqrt_le_sqrt h.le) (Real.sqrt_nonneg _)

lemma clip_value {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ratio x t * x * ratio x t = min x (height t) := by
  rcases le_or_gt x (height t) with h|h
  · rw [ratio_low hx h,one_mul,mul_one,min_eq_left h]
  have z := lt_of_le_of_lt (show 0 ≤ height t from Real.sqrt_nonneg _) h
  rw [ratio_high h,min_eq_right h.le,show ∀ a b : ℝ, a*b*a = a^2*b by intros; ring,
    div_pow,Real.sq_sqrt (show 0 ≤ height t from Real.sqrt_nonneg _),Real.sq_sqrt hx,div_mul_cancel₀ _ z.ne']

lemma ratio_cont (x : ℝ) : Continuous (ratio x) := by
  unfold ratio height
  by_cases h : x = 0
  · simp [h,continuous_const]
  simp only [ite_eq_right h]
  fun_prop

lemma ratio_deriv {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hne : t ≠ x^4) :
    HasDerivAt (ratio x) (if t < x^4 then (8*t)⁻¹ * ratio x t else 0) t := by
  have hc : Continuous height := by unfold height; fun_prop
  split
  · rename_i h
    have g := (above hx ht.le).mp h
    have a := Real.sqrt_pos.mpr ht
    have b := height_pos ht
    have c := Real.sqrt_pos.mpr b
    have z : 0 < x := b.trans g
    have zx := Real.sqrt_pos.mpr z
    have y := (((hasDerivAt_id' t).sqrt ht.ne').sqrt a.ne').sqrt b.ne'
    refine HasDerivAt.congr_of_eventuallyEq (f := fun s => Real.sqrt (height s) / Real.sqrt x) ?_ ?_
    · convert y.div_const (Real.sqrt x) using 1 <;> try rfl
      rw [ratio_high g]
      have eq : Real.sqrt (height t)^2 = height t := Real.sq_sqrt b.le
      have eq' : height t ^ 2 = Real.sqrt t := Real.sq_sqrt a.le
      change _ = _ / (2 * height t) / (2 * Real.sqrt (height t)) / Real.sqrt x
      field_simp
      nlinarith [Real.sq_sqrt ht.le, congrArg (· * (height t * Real.sqrt t)) eq,
        congrArg (· * Real.sqrt t) eq']
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds g)] with s hs
      exact ratio_high hs
  · rename_i h
    have g : x < height t := by
      by_contra! e
      exact hne ((height_pow ht.le).symm.trans
        (le_antisymm (pow_le_pow_left₀ (height_pos ht).le e 4) (by rw [height_pow ht.le]; exact le_of_not_gt h)))
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds g)] with s hs
    exact ratio_low hx (le_of_lt hs)

end
end UI4.Path
