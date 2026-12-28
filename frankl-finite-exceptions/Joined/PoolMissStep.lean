module

public import Joined.PoolTraceBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def isPoolMiss (o : PoolStepOutcome) : Bool := o.1 && decide (o.2 ≠ 0)

/-- Charge an original label missed before switching to the binary input cost. -/
theorem pool_miss_step {M : ℕ} {initial : PoolCounts} {R : ℝ} {p : (Fin M → Bool) → ℝ}
    (hR : 1 < R) (hlog : 4 ≤ Real.log R) {i : ℕ} (hi : i < M)
    {h : Fin i → PoolStepOutcome}
    (hs : (poolHistoryState initial R i h).Valid (M-i))
    (hp : ∀ x, 0 ≤ p x) (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original)
    (hh : 0 < prefixLawMass p i (Prod.fst ∘ h)) :
    let s := poolHistoryState initial R i h
    let c := poolInputProb p i (Prod.fst ∘ h)
    (∑ o, if s.switch R = false ∧ isPoolMiss o = true then poolProcess initial R p i h o else 0) ≤
      (4 / Real.log R) * relativeEntropy univ (bitTransition c)
        (poolUniformInput M initial.original i (Prod.fst ∘ h)) := by
  let s := poolHistoryState initial R i h
  let m := M-i
  let g := Prod.fst ∘ h
  let c := poolInputProb p i g
  let a : ℝ := (s.original : ℝ) / m
  let b : ℝ := (s.selected : ℝ) / m
  let u : ℝ := (s.pool : ℝ) / m
  have hm : (0 : ℝ) < m := by exact_mod_cast show 0 < m by dsimp [m]; omega
  have hc := pool_input_bounds p hp i g
  have he := pool_input_endpoints hi p hp hRank (fun _ _ => 0) g hh
  have hx : s.original = initial.original-membershipCount g := pool_history_original initial R i h
  have ha : 0 ≤ a := by positivity
  have ha₁ : a ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hs.1)
  have h₀ : a = 0 → c = 0 := by
    intro ha₀
    apply he.1
    rw [← hx]
    exact_mod_cast (div_eq_zero_iff.mp ha₀).resolve_right hm.ne'
  have h₁ : a = 1 → c = 1 := by
    intro ha'
    apply he.2
    rw [← hx]
    have hn := (div_eq_iff hm.ne').mp ha'
    rw [one_mul] at hn
    exact_mod_cast hn
  have hua : poolUniformInput M initial.original i g = bitTransition a := by
    unfold poolUniformInput
    rw [← hx, pool_rate_eq hs.1]
  have hD := bit_entropy_nonnegative hc.1 hc.2 ha ha₁ h₀ h₁
  have hcoef : 0 ≤ 4 / Real.log R := by positivity
  change (∑ o, if s.switch R = false ∧ isPoolMiss o = true then poolProcess initial R p i h o else 0) ≤
    (4 / Real.log R) * relativeEntropy univ (bitTransition c) (poolUniformInput M initial.original i g)
  rw [hua]
  by_cases hsw : s.switch R = false
  · rw [pool_process_transition hs]
    simp only [hsw, true_and, PoolCounts.transition, PoolCounts.selectionThreshold, s,
      Bool.false_eq_true, ite_false]
    let v := coupledPoolThreshold a b u c
    have hsum : (∑ o : PoolStepOutcome, if isPoolMiss o = true then poolStepMass c v u o else 0) =
      max 0 (c-v) := by
      rw [Fintype.sum_prod_type, show (univ : Finset Bool) = {true,false} by decide]
      simp only [isPoolMiss, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false,
        sum_const_zero, decide_eq_true_eq, mem_singleton, Bool.true_eq_false, not_false_eq_true,
        sum_insert, sum_singleton, add_zero]
      simpa [Fin.sum_univ_succ] using pool_step_miss_mass hc.2 v u
    have hU : 0 ≤ u := by positivity
    have hv := coupled_pool_threshold_bounds (a := a) (b := b) (p := c) hU
    change (∑ o, if isPoolMiss o = true then poolStepMass c v u o else 0) ≤ _
    rw [hsum]
    by_cases hvc : v < c
    · have ha₀ : 0 < a := by
        by_contra! hn
        rw [h₀ (le_antisymm hn ha)] at hvc
        exact (not_lt_of_ge hv.1) hvc
      have hs' : s.switched = false ∧ (s.pool : ℝ) ≥ Real.sqrt R * s.original ∧
          (s.pool : ℝ) ≥ 2*s.selected := by
        simpa [PoolCounts.switch, Bool.or_eq_false_iff, not_lt, not_or] using hsw
      have hcut : a ≤ u / Real.sqrt R := by
        apply (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
        rw [mul_comm, show Real.sqrt R * a = (Real.sqrt R * s.original) / m by simp [a, mul_div_assoc]]
        exact div_le_div_of_nonneg_right hs'.2.1 hm.le
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hs.2.2.2 hs'.1) hm.le
      have hU' : u ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hs.2.2.1)
      have ha' : a < 1 := by
        have hroot : 1 < Real.sqrt R := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) hR
        have hcut' := (le_div_iff₀ (by linarith : 0 < Real.sqrt R)).mp hcut
        nlinarith [mul_pos ha₀ (sub_pos.mpr hroot)]
      have h1a : 0 < 1-a := sub_pos.mpr ha'
      have hrest : 0 ≤ poolDivergence (1-c) (1-a) := by
        have heq : poolDivergence (1-c) (1-a) = (1-a) * InformationTheory.klFun ((1-c)/(1-a)) := by
          unfold poolDivergence InformationTheory.klFun
          rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ h1a.ne', mul_one]
          ring
        rw [heq]
        exact mul_nonneg h1a.le (InformationTheory.klFun_nonneg (div_nonneg (sub_nonneg.mpr hc.2) h1a.le))
      have hh := coupled_pool_miss_cost ha₀ hab hU (by linarith) hcut hvc
      rw [max_eq_right (sub_nonneg.mpr hvc.le), bit_entropy_eq]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by linarith : 0 < Real.log R)).mpr
      nlinarith [mul_nonneg hc.1 (show 0 ≤ Real.log R - 4 by linarith),
        mul_nonneg hv.1 (show 0 ≤ Real.log R by linarith)]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hvc))]
      exact mul_nonneg hcoef hD
  · simpa only [hsw, Bool.true_eq_false, false_and, ite_false, sum_const_zero] using mul_nonneg hcoef hD

end WindowCompare
