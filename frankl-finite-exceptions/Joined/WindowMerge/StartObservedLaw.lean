module

import all Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Joined.WindowMerge.StartJointProduct

@[expose] public section

open scoped BigOperators Interval
open MeasureTheory Set

namespace WindowMerge

noncomputable section

private def coordinateMark {ι : Type*} (t : ι → ℝ) (a b : ι → Fin 3) (u : ℝ) : ι → Fin 3 :=
  fun i => if u ≤ t i then b i else a i

private theorem coordinate_mark_integrable {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (a b : ι → Fin 3) (f : (ι → Fin 3) → ℝ) (L R : ℝ) :
    IntervalIntegrable (fun u => f (coordinateMark t a b u)) volume L R := by
  classical
  let : MeasurableSpace (Fin 3) := ⊤
  let : MeasurableSingletonClass (Fin 3) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun u => f (coordinateMark t a b u)) := by
    apply (measurable_of_finite f).comp
    apply Measurable.of_eval
    intro i
    exact measurable_const.ite measurableSet_Iic measurable_const
  let B := ∑ y : ι → Fin 3, |f y|
  have hB (u : ℝ) : ‖f (coordinateMark t a b u)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ _)
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_const (c := B) (a := L) (b := R)).def'.mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall hB)

private theorem joint_observed_integrable
    {ι β : Type*} [Fintype ι] [Fintype β] {X Y : Type*}
    (t : ι → ℝ) (r : β → ℝ) (a₀ a₁ b₀ b₁ : Fin 3) (L R : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (h : X → Y → ℝ) :
    IntervalIntegrable (fun u => h (F (observeMark t a₀ a₁ u)) (G (observeMark r b₀ b₁ u))) volume L R := by
  let a : ι ⊕ β → Fin 3 := Sum.elim (fun _ => a₀) (fun _ => b₀)
  let b : ι ⊕ β → Fin 3 := Sum.elim (fun _ => a₁) (fun _ => b₁)
  exact coordinate_mark_integrable (Sum.elim t r) a b
    (fun p => h (F (p ∘ Sum.inl)) (G (p ∘ Sum.inr))) L R

def observedMarkMass {ι β X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (t : ι → ℝ) (r : β → ℝ) (a₀ a₁ b₀ b₁ : Fin 3) (L R : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (x : X) (y : Y) : ℝ :=
  ∫ u in L..R, if F (observeMark t a₀ a₁ u) = x ∧ G (observeMark r b₀ b₁ u) = y
    then 1 else 0

private theorem observed_mark_mass_nonneg {ι β X Y : Type*}
    [DecidableEq X] [DecidableEq Y] (t : ι → ℝ) (r : β → ℝ)
    (a₀ a₁ b₀ b₁ : Fin 3) (L R : ℝ) (hLR : L ≤ R)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (x : X) (y : Y) :
    0 ≤ observedMarkMass t r a₀ a₁ b₀ b₁ L R F G x y := by
  apply intervalIntegral.integral_nonneg hLR
  intro u _
  split <;> norm_num

private theorem observed_mark_pairing {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (t : ι → ℝ) (r : β → ℝ) (a₀ a₁ b₀ b₁ : Fin 3) (L R : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (f : X → ℝ) (g : Y → ℝ) :
    (∑ x, ∑ y, observedMarkMass t r a₀ a₁ b₀ b₁ L R F G x y*f x*g y) =
      ∫ u in L..R, f (F (observeMark t a₀ a₁ u))*g (G (observeMark r b₀ b₁ u)) := by
  let I (x : X) (y : Y) (u : ℝ) := (if F (observeMark t a₀ a₁ u) = x ∧
      G (observeMark r b₀ b₁ u) = y then (1:ℝ) else 0)*f x*g y
  have hi (x : X) (y : Y) : IntervalIntegrable (I x y) volume L R :=
    joint_observed_integrable t r a₀ a₁ b₀ b₁ L R F G
      (fun xx yy => (if xx = x ∧ yy = y then 1 else 0)*f x*g y)
  have he (x : X) (y : Y) : observedMarkMass t r a₀ a₁ b₀ b₁ L R F G x y*f x*g y =
      ∫ u in L..R, I x y u := by
    simp only [I,observedMarkMass,intervalIntegral.integral_mul_const]
  have hinner (x : X) : (∑ y, ∫ u in L..R, I x y u) = ∫ u in L..R, ∑ y, I x y u := by
    rw [intervalIntegral.integral_finsetSum]
    exact fun y _ => hi x y
  simp_rw [he,hinner]
  rw [← intervalIntegral.integral_finsetSum]
  · congr 1
    funext u
    simp only [I,ite_and,ite_mul,one_mul,zero_mul,eq_comm,Finset.sum_ite_irrel,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
  · intro x _
    have heq : (∑ y, I x y) = (fun u => ∑ y, I x y u) := by
      funext u
      exact Finset.sum_apply u Finset.univ (I x)
    rw [← heq]
    exact IntervalIntegrable.sum Finset.univ (fun y _ => hi x y)

def startUnmarkedMass (v : Fin 3 → ℝ) (κ L R : ℝ) (a b o : Fin 3) : ℝ :=
  1 - κ*R*(max (v a-v b) 0 + max (v b-v o) 0) -
    κ*(-L)*(max (v b-v a) 0 + max (v o-v b) 0)

abbrev tripleFirst : Fin 3 := (Fin.last 0).castSucc.castSucc
abbrev tripleSecond : Fin 3 := (Fin.last 1).castSucc
abbrev tripleThird : Fin 3 := Fin.last 2

/-- Joint law of the observations in one triple. The negative-time mark
components use the order immediately before the mark, and the unmarked
component uses the order at time zero. -/
def oneSidedObservedJoint {ι β X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (x : X) (y : Y) : ℝ :=
  (∑ e : Equiv.Perm (Fin 3),
    ((if F (fun _ => e tripleFirst) = x ∧ G (fun _ => e tripleSecond) = y then
      startUnmarkedMass v κ L R (e tripleFirst) (e tripleSecond) (e tripleThird) else tripleFirst) +
      κ*max (v (e tripleFirst)-v (e tripleSecond)) 0 *
        observedMarkMass t (fun _ => z) (e tripleFirst) (e tripleSecond) (e tripleSecond) (e tripleFirst) L R F G x y +
      κ*max (v (e tripleSecond)-v (e tripleThird)) 0 *
        observedMarkMass t (fun i => z+r i) (e tripleFirst) (e tripleFirst) (e tripleSecond) (e tripleThird) L R F G x y)) /
    (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)

theorem one_sided_observed_joint_nonneg {ι β X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y)
    (hκ : 0 ≤ κ) (hLR : L ≤ R)
    (hmark : ∀ a b o, 0 ≤ startUnmarkedMass v κ L R a b o) (x : X) (y : Y) :
    0 ≤ oneSidedObservedJoint v t r κ L R z F G x y := by
  unfold oneSidedObservedJoint
  refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
  have h₀ : 0 ≤ if F (fun _ => e 0) = x ∧ G (fun _ => e 1) = y then
      startUnmarkedMass v κ L R (e 0) (e 1) (e 2) else 0 := by
    split
    · exact hmark _ _ _
    · exact le_refl _
  exact add_nonneg (add_nonneg h₀ (mul_nonneg (mul_nonneg hκ (le_max_right _ _))
    (observed_mark_mass_nonneg _ _ _ _ _ _ _ _ hLR F G x y)))
    (mul_nonneg (mul_nonneg hκ (le_max_right _ _))
      (observed_mark_mass_nonneg _ _ _ _ _ _ _ _ hLR F G x y))

private def observedPairing {X Y : Type*} [Fintype X] [Fintype Y]
    (J : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  ∑ x, ∑ y, J x y*f x*g y

private theorem observed_pairing_average {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (M : E → X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (N : ℝ) :
    observedPairing (fun x y => (∑ e, M e x y)/N) f g =
      (∑ e, observedPairing (M e) f g)/N := by
  have hs : (∑ x, ∑ y, ∑ e, M e x y*f x*g y) =
      ∑ e, ∑ x, ∑ y, M e x y*f x*g y := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset E))]
    exact Finset.sum_comm
  simp only [observedPairing,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,hs]

private theorem observed_pairing_add {X Y : Type*} [Fintype X] [Fintype Y]
    (J K : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    observedPairing (J+K) f g = observedPairing J f g+observedPairing K f g := by
  simp only [observedPairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem observed_pairing_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (J : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (c : ℝ) :
    observedPairing (fun x y => c*J x y) f g = c*observedPairing J f g := by
  simp only [observedPairing,Finset.mul_sum,mul_assoc]

private theorem observed_pairing_atom {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (x₀ : X) (y₀ : Y) (c : ℝ) (f : X → ℝ) (g : Y → ℝ) :
    observedPairing (fun x y => if x₀ = x ∧ y₀ = y then c else 0) f g = c*f x₀*g y₀ := by
  simp only [observedPairing,ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
theorem one_sided_observed_test {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (f : X → ℝ) (g : Y → ℝ) :
    (∑ x, ∑ y, oneSidedObservedJoint v t r κ L R z F G x y*f x*g y) =
      (∑ e : Equiv.Perm (Fin 3),
        (startUnmarkedMass v κ L R (e 0) (e 1) (e 2)*f (F (fun _ => e 0))*g (G (fun _ => e 1)) +
        κ*max (v (e 0)-v (e 1)) 0 *
          (∫ u in L..R, f (F (observeMark t (e 0) (e 1) u)) *
            g (G (fun _ => if u ≤ z then e 0 else e 1))) +
        κ*max (v (e 1)-v (e 2)) 0 * f (F (fun _ => e 0)) *
          (∫ u in L..R, g (G (observeMark r (e 1) (e 2) (u-z)))))) /
      (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) := by

  let M (e : Equiv.Perm (Fin 3)) (x : X) (y : Y) :=
    (if F (fun _ => e 0) = x ∧ G (fun _ => e 1) = y then
      startUnmarkedMass v κ L R (e 0) (e 1) (e 2) else 0) +
      κ*max (v (e 0)-v (e 1)) 0 *
        observedMarkMass t (fun _ => z) (e 0) (e 1) (e 1) (e 0) L R F G x y +
      κ*max (v (e 1)-v (e 2)) 0 *
        observedMarkMass t (fun i => z+r i) (e 0) (e 0) (e 1) (e 2) L R F G x y
  change observedPairing (fun x y => (∑ e, M e x y)/(Fintype.card (Equiv.Perm (Fin 3)) : ℝ)) f g = _
  rw [observed_pairing_average]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  let U (x : X) (y : Y) := if F (fun _ => e 0) = x ∧ G (fun _ => e 1) = y then
    startUnmarkedMass v κ L R (e 0) (e 1) (e 2) else 0
  let V (x : X) (y : Y) := κ*max (v (e 0)-v (e 1)) 0 *
    observedMarkMass t (fun _ => z) (e 0) (e 1) (e 1) (e 0) L R F G x y
  let W (x : X) (y : Y) := κ*max (v (e 1)-v (e 2)) 0 *
    observedMarkMass t (fun i => z+r i) (e 0) (e 0) (e 1) (e 2) L R F G x y
  change observedPairing (U+V+W) f g = _
  rw [observed_pairing_add,observed_pairing_add]
  have hU : observedPairing U f g = startUnmarkedMass v κ L R (e 0) (e 1) (e 2) *
      f (F (fun _ => e 0))*g (G (fun _ => e 1)) := observed_pairing_atom _ _ _ _ _
  have hV : observedPairing V f g = κ*max (v (e 0)-v (e 1)) 0 *
      (∫ u in L..R, f (F (observeMark t (e 0) (e 1) u)) *
        g (G (fun _ => if u ≤ z then e 0 else e 1))) := by
    unfold V
    rw [observed_pairing_mul]
    unfold observedPairing
    exact congrArg (fun x : ℝ => κ*max (v (e 0)-v (e 1)) 0*x)
      (observed_mark_pairing t (fun _ : β => z) (e 0) (e 1) (e 1) (e 0) L R F G f g)
  have hW : observedPairing W f g = κ*max (v (e 1)-v (e 2)) 0 * f (F (fun _ => e 0)) *
      (∫ u in L..R, g (G (observeMark r (e 1) (e 2) (u-z)))) := by
    have hp₂ (u : ℝ) : observeMark t (e 0) (e 0) u = fun _ => e 0 := by
      funext j
      simp [observeMark]
    have hp₃ (u : ℝ) : observeMark (fun j => z+r j) (e 1) (e 2) u =
        observeMark r (e 1) (e 2) (u-z) := by
      funext j
      have he : u ≤ z+r j ↔ u-z ≤ r j := by constructor <;> intro h <;> linarith
      simp only [observeMark,he]
    unfold W
    rw [observed_pairing_mul]
    unfold observedPairing
    rw [observed_mark_pairing]
    simp only [hp₂,hp₃,intervalIntegral.integral_const_mul,mul_assoc]
  rw [hU,hV,hW]

theorem one_sided_observed_start_difference {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R lo hi : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (f : X → ℝ) (g : Y → ℝ):
    (∑ x, ∑ y, (oneSidedObservedJoint v t r κ L R hi F G x y-
        oneSidedObservedJoint v t r κ L R lo F G x y)*f x*g y) =
      oneSidedStartDifference v t r (f ∘ F) (g ∘ G) κ L R lo hi := by
  simp only [sub_mul,Finset.sum_sub_distrib,one_sided_observed_test,← sub_div]
  unfold oneSidedStartDifference
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  let fx := f ∘ F
  let gx := g ∘ G
  have hiA (z : ℝ) :
      IntervalIntegrable (fun u => fx (observeMark t (e 0) (e 1) u) *
        gx (fun _ => if u ≤ z then e 0 else e 1)) volume L R :=
    joint_observed_integrable t (fun _ : β => z) (e 0) (e 1) (e 1) (e 0) L R F G (fun x y => f x*g y)
  have hab :
      (∫ u in L..R, fx (observeMark t (e 0) (e 1) u) *
        (gx (fun _ => if u ≤ hi then e 0 else e 1)-gx (fun _ => if u ≤ lo then e 0 else e 1))) =
      (∫ u in L..R, fx (observeMark t (e 0) (e 1) u)*gx (fun _ => if u ≤ hi then e 0 else e 1)) -
      (∫ u in L..R, fx (observeMark t (e 0) (e 1) u)*gx (fun _ => if u ≤ lo then e 0 else e 1)) := by
    simp only [mul_sub,intervalIntegral.integral_sub (hiA hi) (hiA lo)]
  change _ = κ*max (v (e 0)-v (e 1)) 0 *
    (∫ u in L..R, fx (observeMark t (e 0) (e 1) u) *
      (gx (fun _ => if u ≤ hi then e 0 else e 1)-gx (fun _ => if u ≤ lo then e 0 else e 1))) +
    κ*max (v (e 1)-v (e 2)) 0 * fx (fun _ => e 0) *
      ((∫ u in L..R, gx (observeMark r (e 1) (e 2) (u-hi))) -
        (∫ u in L..R, gx (observeMark r (e 1) (e 2) (u-lo))))
  rw [hab]
  dsimp only [fx,gx,Function.comp_apply]
  ring

theorem start_unmarked_mass_lower (v : Fin 3 → ℝ) (τ κ L R : ℝ)
    (hτ : 0 ≤ τ) (hv : ∀ a, |v a| ≤ τ) (hκ : 0 ≤ κ) (hL : L ≤ 0) (hR : 0 ≤ R)
    (a b o : Fin 3) : 1-4*κ*τ*(R-L) ≤ startUnmarkedMass v κ L R a b o := by
  have hg (a b : Fin 3) : max (v a-v b) 0 ≤ 2*τ :=
    max_le (by linarith only [le_abs_self (v a), neg_le_abs (v b),hv a,hv b]) (by positivity)
  have hpos := mul_le_mul_of_nonneg_left (add_le_add (hg a b) (hg b o)) (mul_nonneg hκ hR)
  have hneg := mul_le_mul_of_nonneg_left (add_le_add (hg b a) (hg o b))
    (mul_nonneg hκ (neg_nonneg.mpr hL))
  unfold startUnmarkedMass
  nlinarith only [hpos,hneg]

theorem one_sided_observed_rare_rare_zero {ι β A B : Type*} [DecidableEq A] [DecidableEq B]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (F : (ι → Fin 3) → Fin 3 ⊕ A) (G : (β → Fin 3) → Fin 3 ⊕ B)
    (hF : ∀ a, F (fun _ => a) = .inl a) (hG : ∀ b, G (fun _ => b) = .inl b)
    (x : A) (y : B) :
    oneSidedObservedJoint v t r κ L R z F G (.inr x) (.inr y) = 0 := by
  have hab (a b : Fin 3) (u : ℝ) :
      G (observeMark (fun _ : β => z) b a u) ≠ .inr y := by
    by_cases hu : u ≤ z
    · have he : observeMark (fun _ : β => z) b a u = fun _ => a := by funext j; simp [observeMark,hu]
      rw [he,hG]
      exact Sum.inl_ne_inr
    · have he : observeMark (fun _ : β => z) b a u = fun _ => b := by funext j; simp [observeMark,hu]
      rw [he,hG]
      exact Sum.inl_ne_inr
  have hbo (a : Fin 3) (u : ℝ) :
      F (observeMark t a a u) ≠ .inr x := by
    have he : observeMark t a a u = fun _ => a := by funext j; simp [observeMark]
    rw [he,hF]
    exact Sum.inl_ne_inr
  simp [oneSidedObservedJoint,hF,hG,observedMarkMass,hab,hbo]

private theorem perm_order_prefix_count (a b : Fin 3) :
    (∑ e : Equiv.Perm (Fin 3), if e 0 = a ∧ e 1 = b then (1:ℕ) else 0) =
      if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

theorem one_sided_observed_baseline {ι β A B : Type*} [DecidableEq A] [DecidableEq B]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z e : ℝ)
    (F : (ι → Fin 3) → Fin 3 ⊕ A) (G : (β → Fin 3) → Fin 3 ⊕ B)
    (hF : ∀ a, F (fun _ => a) = .inl a) (hG : ∀ b, G (fun _ => b) = .inl b)
    (hκ : 0 ≤ κ) (hLR : L ≤ R) (he : e ≤ 1)
    (hmark : ∀ a b o, 1-e ≤ startUnmarkedMass v κ L R a b o)
    (x : Fin 3 ⊕ A) (y : Fin 3 ⊕ B) :
    (1-e)*distinctConstantPaths x y ≤ oneSidedObservedJoint v t r κ L R z F G x y := by
  have hmark₀ (a b o : Fin 3) : 0 ≤ startUnmarkedMass v κ L R a b o :=
    (sub_nonneg.mpr he).trans (hmark a b o)
  rcases x with a | x <;> rcases y with b | y
  all_goals try (simp only [distinctConstantPaths,mul_zero]; exact one_sided_observed_joint_nonneg v t r κ L R z F G hκ hLR hmark₀ _ _)
  let P (q : Equiv.Perm (Fin 3)) : ℝ := if q 0 = a ∧ q 1 = b then 1 else 0
  have hP : (∑ q, P q) = if a = b then (0:ℝ) else 1 := by
    simpa only [P,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ℝ)) (perm_order_prefix_count a b)
  have hden : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
    norm_num [Fintype.card_perm]
  have hscale : (1-e)*distinctConstantPaths (.inl a : Fin 3 ⊕ A) (.inl b : Fin 3 ⊕ B) =
      ((1-e)*(∑ q, P q))/6 := by
    rw [hP]
    by_cases h : a = b <;> simp [distinctConstantPaths,h] <;> ring
  rw [hscale,oneSidedObservedJoint,hden]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have h₀ : (1-e)*P q ≤ if F (fun _ => q 0) = Sum.inl a ∧ G (fun _ => q 1) = Sum.inl b then
      startUnmarkedMass v κ L R (q 0) (q 1) (q 2) else 0 := by
    simp only [P,hF,hG,Sum.inl.injEq]
    split
    · rw [mul_one]
      exact hmark _ _ _
    · rw [mul_zero]
  exact h₀.trans ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg hκ (le_max_right _ _))
    (observed_mark_mass_nonneg _ _ _ _ _ _ _ _ hLR F G _ _))).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hκ (le_max_right _ _))
      (observed_mark_mass_nonneg _ _ _ _ _ _ _ _ hLR F G _ _))))

theorem one_sided_observed_mass {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) :
    (∑ x, ∑ y, oneSidedObservedJoint v t r κ L R z F G x y) = 1 := by
  have h := one_sided_observed_test v t r κ L R z F G (fun _ => 1) (fun _ => 1)
  simp only [mul_one,intervalIntegral.integral_const,smul_eq_mul] at h
  rw [h]
  let sAB (e : Equiv.Perm (Fin 3)) := max (v (e 0)-v (e 1)) 0
  let sBO (e : Equiv.Perm (Fin 3)) := max (v (e 1)-v (e 2)) 0
  let tAB (e : Equiv.Perm (Fin 3)) := max (v (e 1)-v (e 0)) 0
  let tBO (e : Equiv.Perm (Fin 3)) := max (v (e 2)-v (e 1)) 0
  have hAB : (∑ e, tAB e) = ∑ e, sAB e := by
    have he := Equiv.sum_comp (Equiv.equivCongr (Equiv.swap (0 : Fin 3) 1) (Equiv.refl (Fin 3))) sAB
    simpa [sAB,tAB,Equiv.equivCongr_apply_apply] using he
  have hBO : (∑ e, tBO e) = ∑ e, sBO e := by
    have he := Equiv.sum_comp (Equiv.equivCongr (Equiv.swap (1 : Fin 3) 2) (Equiv.refl (Fin 3))) sBO
    simpa [sBO,tBO,Equiv.equivCongr_apply_apply] using he
  have hcard : 0 < (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_iff hcard.ne').2
  have hs (e : Equiv.Perm (Fin 3)) :
      startUnmarkedMass v κ L R (e 0) (e 1) (e 2) + κ*sAB e*(R-L) + κ*sBO e*(R-L) =
        1 + (κ*L)*(tAB e+tBO e) - (κ*L)*(sAB e+sBO e) := by
    dsimp [startUnmarkedMass,sAB,sBO,tAB,tBO]
    ring
  change (∑ e, (startUnmarkedMass v κ L R (e 0) (e 1) (e 2) +
      κ*sAB e*(R-L)+κ*sBO e*(R-L))) = _
  simp only [hs,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hAB,hBO,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,add_sub_cancel_right,one_mul]

theorem one_sided_start_difference_coefficient {ι β : Type*} [Fintype β]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R lo hi : ℝ)
    (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    oneSidedStartDifference v t r f g κ L R lo hi =
      κ*(hi-lo)*((∑ e : Equiv.Perm (Fin 3), oneSidedMarkCoefficient v f g side (e 0) (e 1) (e 2)) /
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)) := by
  unfold oneSidedStartDifference
  have he (e : Equiv.Perm (Fin 3)) := one_sided_triple_start_difference
    t r f g (e 0) (e 1) (e 2) v κ L R lo hi hL hlohi hR hLBO hRBO side hside
  simp_rw [he]
  change (∑ e : Equiv.Perm (Fin 3), κ*(hi-lo) *
    oneSidedMarkCoefficient v f g side (e 0) (e 1) (e 2)) /
    (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = _
  rw [← Finset.mul_sum,mul_div_assoc]

end
end WindowMerge
