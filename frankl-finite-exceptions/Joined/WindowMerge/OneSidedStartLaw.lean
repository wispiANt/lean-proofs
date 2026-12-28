module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Interval
open MeasureTheory Set

namespace WindowMerge

noncomputable section

/-- Read the observation times on the two sides of a one-mark exchange.
The jump is encoded by its letters immediately before the mark. -/
def observeMark {ι α : Type*} (t : ι → ℝ) (a b : α) (u : ℝ) : ι → α :=
  fun i => if u ≤ t i then b else a

/-- In the AB contribution, the start change only sees marks between the
two starts. On that interval all A observations are the same constant
letter when they lie on one side. -/
theorem one_sided_AB_test_difference {ι β α : Type*}
    (t : ι → ℝ) (φ : (ι → α) → ℝ) (g : (β → α) → ℝ)
    (a b : α) (lo hi u : ℝ) (hlohi : lo ≤ hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    φ (observeMark t a b u) *
      (g (fun _ => if u ≤ hi then a else b)-g (fun _ => if u ≤ lo then a else b)) =
      if u ∈ Ioc lo hi then
        φ (fun _ => if side then a else b) * (g (fun _ => a)-g (fun _ => b)) else 0 := by
  by_cases hlow : u ≤ lo
  · have hhigh := hlow.trans hlohi
    simp [hlow,hhigh,not_lt.mpr hlow]
  · by_cases hhigh : u ≤ hi
    · have hu : u ∈ Ioc lo hi := ⟨lt_of_not_ge hlow,hhigh⟩
      have he : observeMark t a b u = fun _ => if side then a else b := by
        funext i
        cases side
        · have hs : hi ≤ t i := hside i
          simp [observeMark,hhigh.trans hs]
        · have hs : t i ≤ lo := hside i
          simp [observeMark,not_le.mpr (hs.trans_lt (lt_of_not_ge hlow))]
      simp [he,hu,hlow,hhigh]
    · simp [hlow,hhigh]

/-- The integrated AB difference is supported on constant observations
and pays exactly the distance between the starts. -/
theorem one_sided_AB_integral_difference {ι β α : Type*}
    (t : ι → ℝ) (φ : (ι → α) → ℝ) (g : (β → α) → ℝ)
    (a b : α) (L R lo hi : ℝ) (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    (∫ u in L..R, φ (observeMark t a b u) *
      (g (fun _ => if u ≤ hi then a else b)-g (fun _ => if u ≤ lo then a else b))) =
      (hi-lo)*φ (fun _ => if side then a else b)*(g (fun _ => a)-g (fun _ => b)) := by
  let z := φ (fun _ => if side then a else b)*(g (fun _ => a)-g (fun _ => b))
  have he (u : ℝ) :
      φ (observeMark t a b u) *
        (g (fun _ => if u ≤ hi then a else b)-g (fun _ => if u ≤ lo then a else b)) =
        {x : ℝ | x ≤ hi}.indicator (fun _ => z) u -
          {x : ℝ | x ≤ lo}.indicator (fun _ => z) u := by
    rw [one_sided_AB_test_difference t φ g a b lo hi u hlohi side hside]
    change (if u ∈ Ioc lo hi then z else 0) = _
    simp only [Set.indicator_apply,Set.mem_setOf_eq,Set.mem_Ioc]
    by_cases hu : u ≤ lo
    · simp [hu,hu.trans hlohi,not_lt.mpr hu]
    · by_cases hh : u ≤ hi <;> simp [hh,hu,lt_of_not_ge hu]
  simp_rw [he]
  have hLR := hL.trans (hlohi.trans hR)
  have hint (x : ℝ) : IntervalIntegrable ({u : ℝ | u ≤ x}.indicator (fun _ => z)) volume L R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLR]
    exact ((intervalIntegrable_const (c := z) (a := L) (b := R)).1).indicator measurableSet_Iic
  rw [intervalIntegral.integral_sub (hint hi) (hint lo),
    intervalIntegral.integral_indicator (f := fun _ => z) ⟨hL.trans hlohi,hR⟩,
    intervalIntegral.integral_indicator (f := fun _ => z) ⟨hL,hlohi.trans hR⟩]
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  dsimp [z]
  ring


private theorem intervalIntegrable_observeMark {ι α : Type*} [Fintype ι] [Fintype α]
    (t : ι → ℝ) (a b : α) (g : (ι → α) → ℝ) (L R : ℝ) :
    IntervalIntegrable (fun u => g (observeMark t a b u)) volume L R := by
  classical
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hf : Measurable (fun u => g (observeMark t a b u)) := by
    apply (measurable_of_finite g).comp
    apply measurable_pi_lambda
    intro i
    exact measurable_const.ite measurableSet_Iic measurable_const
  let B := ∑ y : ι → α, |g y|
  have hB (u : ℝ) : ‖g (observeMark t a b u)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (Finset.mem_univ _)
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_const (c := B) (a := L) (b := R)).def'.mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- For the BO mark, changing start translates the integration window in
relative time. The two exposed boundary strips see constant paths. -/
theorem one_sided_BO_integral_difference {ι α : Type*} [Fintype ι] [Fintype α]
    (t : ι → ℝ) (g : (ι → α) → ℝ) (b o : α) (L R lo hi : ℝ)
    (hlohi : lo ≤ hi)
    (hL : ∀ i, L-lo ≤ t i) (hR : ∀ i, t i ≤ R-hi) :
    (∫ u in L..R, g (observeMark t b o (u-hi))) -
      (∫ u in L..R, g (observeMark t b o (u-lo))) =
        (hi-lo)*(g (fun _ => o)-g (fun _ => b)) := by
  let f (u : ℝ) := g (observeMark t b o u)
  change (∫ u in L..R, f (u-hi))-(∫ u in L..R, f (u-lo)) = _
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_right]
  have hint (a b : ℝ) : IntervalIntegrable f volume a b := intervalIntegrable_observeMark t _ _ g a b
  have hleft : (∫ u in L-hi..L-lo, f u) = (hi-lo)*g (fun _ => o) := by
    rw [intervalIntegral.integral_congr (g := fun _ => g (fun _ => o))]
    · simp [intervalIntegral.integral_const]
    · intro u hu
      have hU : u ≤ L-lo := by
        rw [uIcc_of_le (by linarith : L-hi ≤ L-lo)] at hu
        exact hu.2
      dsimp only [f]
      congr 1
      funext i
      simp [observeMark,hU.trans (hL i)]
  have hright : (∫ u in R-hi..R-lo, f u) = (hi-lo)*g (fun _ => b) := by
    have hb : R-hi ≤ R-lo := by linarith
    rw [intervalIntegral.integral_of_le hb]
    have he : (∫ u in Ioc (R-hi) (R-lo), f u) = ∫ u in Ioc (R-hi) (R-lo), g (fun _ => b) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp only [f]
      congr 1
      funext i
      simp [observeMark,not_le.mpr ((hR i).trans_lt hu.1)]
    rw [he,← intervalIntegral.integral_of_le hb]
    simp [intervalIntegral.integral_const]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (L-hi) (L-lo)) (hint (L-lo) (R-hi))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (L-lo) (R-hi)) (hint (R-hi) (R-lo))
  linarith only [hleft,hright,h1,h2]

/-- The exact contribution of an ordered pre-mark triple to the change
of start. The AB and BO start effects are both supported on constant
observations. The no-mark terms cancel in the difference. -/
theorem one_sided_triple_start_difference {ι β α : Type*} [Fintype β] [Fintype α]
    (t : ι → ℝ) (r : β → ℝ) (φ : (ι → α) → ℝ) (g : (β → α) → ℝ)
    (a b o : α) (v : α → ℝ) (κ L R lo hi : ℝ)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    κ*max (v a-v b) 0 *
      (∫ u in L..R, φ (observeMark t a b u) *
        (g (fun _ => if u ≤ hi then a else b)-g (fun _ => if u ≤ lo then a else b))) +
    κ*max (v b-v o) 0 * φ (fun _ => a) *
      ((∫ u in L..R, g (observeMark r b o (u-hi))) -
        (∫ u in L..R, g (observeMark r b o (u-lo)))) =
      κ*(hi-lo)*(max (v a-v b) 0 * φ (fun _ => if side then a else b) *
        (g (fun _ => a)-g (fun _ => b)) +
        max (v b-v o) 0 * φ (fun _ => a) * (g (fun _ => o)-g (fun _ => b))) := by
  rw [one_sided_AB_integral_difference t φ g a b L R lo hi hL hlohi hR side hside,
    one_sided_BO_integral_difference r g b o L R lo hi hlohi hLBO hRBO]
  ring

/-- The one-coordinate mixed difference kills the B marginal after
averaging the order of the triple. -/
theorem one_sided_triple_B_marginal_cancels (v g : Fin 3 → ℝ) :
    (∑ e : Equiv.Perm (Fin 3), (max (v (e 0)-v (e 1)) 0 * (g (e 0)-g (e 1)) +
      max (v (e 1)-v (e 2)) 0 * (g (e 2)-g (e 1)))) = 0 := by
  classical
  let rot : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  let e₀ : Equiv.Perm (Equiv.Perm (Fin 3)) := Equiv.equivCongr rot.symm (Equiv.refl _)
  let f (e : Equiv.Perm (Fin 3)) := max (v (e 0)-v (e 1)) 0 * (g (e 0)-g (e 1))
  have hr0 : rot 0 = 1 := by decide
  have hr1 : rot 1 = 2 := by decide
  have h (e : Equiv.Perm (Fin 3)) :
      f (e₀ e) = max (v (e 1)-v (e 2)) 0 * (g (e 1)-g (e 2)) := by
    change max (v (e (rot 0))-v (e (rot 1))) 0 * (g (e (rot 0))-g (e (rot 1))) = _
    rw [hr0,hr1]
  calc
    _ = (∑ e, f e)-(∑ e, f (e₀ e)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [h]; dsimp [f]; ring
    _ = 0 := by rw [Equiv.sum_comp,sub_self]

end
end WindowMerge
