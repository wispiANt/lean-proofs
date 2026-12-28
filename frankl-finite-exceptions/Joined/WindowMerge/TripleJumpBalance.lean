module

public import Joined.WindowMerge.Orientation
public import Joined.WindowMerge.TripleJumpOperator

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private def cycleTriple : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def reorderTriple (e : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Equiv.Perm (Fin 3)) :=
  Equiv.equivCongr e.symm (Equiv.refl (Fin 3))

private theorem reorder_triple_apply (q e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    reorderTriple q e i = e (q i) := by
  simp [reorderTriple,Equiv.equivCongr_apply_apply]

private theorem pos_gap_antisym (x y : ℝ) : max (x-y) 0-max (y-x) 0 = x-y := by
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

/-- The AB jump reads A after that jump. The BO jump leaves A in the
same state. Their averaged signed contribution is exactly the
two-test kernel, by cancellation over the six orders. -/
theorem triple_jump_read_balance (v f g : Fin 3 → ℝ) (κ : ℝ) :
    (∑ e : Equiv.Perm (Fin 3),
      (κ*max (v (e 0)-v (e 1)) 0*f (e 1)*(g (e 0)-g (e 1)) +
        κ*max (v (e 1)-v (e 2)) 0*f (e 0)*(g (e 2)-g (e 1)))) =
    ∑ e : Equiv.Perm (Fin 3), κ*max (v (e 0)-v (e 1)) 0*(f (e 0)-f (e 1))*(g (e 1)-g (e 2)) := by
  let W (e : Equiv.Perm (Fin 3)) := max (v (e 0)-v (e 1)) 0
  let D (e : Equiv.Perm (Fin 3)) :=
    f (e 0)*g (e 1)-f (e 1)*g (e 0)+f (e 2)*(g (e 0)-g (e 1))-(f (e 0)-f (e 1))*g (e 2)
  let R := reorderTriple cycleTriple
  let S := reorderTriple (Equiv.swap (0:Fin 3) 1)
  have hR (e : Equiv.Perm (Fin 3)) :
      (R e 0 = e 2) ∧ (R e 1 = e 0) ∧ (R e 2 = e 1) := by
    simp only [R,reorder_triple_apply,
      show cycleTriple 0 = 2 by decide,show cycleTriple 1 = 0 by decide,show cycleTriple 2 = 1 by decide,and_self]
  have hS (e : Equiv.Perm (Fin 3)) :
      (S e 0 = e 1) ∧ (S e 1 = e 0) ∧ (S e 2 = e 2) := by
    simp only [S,reorder_triple_apply,
      show Equiv.swap (0:Fin 3) 1 0 = 1 by decide,show Equiv.swap (0:Fin 3) 1 1 = 0 by decide,
      show Equiv.swap (0:Fin 3) 1 2 = 2 by decide,and_self]
  have hdR e : D (R e) = D e := by
    simp only [D,(hR e).1,(hR e).2.1,(hR e).2.2]
    ring
  have hdS e : D (S e) = -D e := by
    simp only [D,(hS e).1,(hS e).2.1,(hS e).2.2]
    ring
  have hW e : W e-W (S e) = v (e 0)-v (e 1) := by
    simpa only [W,(hS e).1,(hS e).2.1] using pos_gap_antisym (v (e 0)) (v (e 1))
  let Q (e : Equiv.Perm (Fin 3)) := (v (e 0)-v (e 1))*D e
  let V (e : Equiv.Perm (Fin 3)) := W e*D e
  have hQ : (∑ e, Q e) = 0 := by
    have hcycle : (∑ e, (Q e + Q (R e) + Q (R (R e)))) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      simp only [Q,hdR,(hR e).1,(hR e).2.1,(hR e).2.2,(hR (R e)).1,(hR (R e)).2.1]
      ring
    simp only [Finset.sum_add_distrib] at hcycle
    rw [show (∑ e, Q (R (R e))) = ∑ e, Q e from Equiv.sum_comp (R.trans R) Q,
      Equiv.sum_comp R Q] at hcycle
    linarith only [hcycle]
  have hV : (∑ e, V e) = 0 := by
    have he (e : Equiv.Perm (Fin 3)) : V e + V (S e) = Q e := by
      simp only [V,Q,hdS]
      rw [← hW]
      ring
    have hh : (∑ e, (V e + V (S e))) = 0 := by simp only [he,hQ]
    simp only [Finset.sum_add_distrib,Equiv.sum_comp S] at hh
    linarith only [hh]
  let J (e : Equiv.Perm (Fin 3)) := κ*W e*f (e 2)*(g (e 1)-g (e 0))
  have hbo (e : Equiv.Perm (Fin 3)) :
      κ*max (v (e 1)-v (e 2)) 0*f (e 0)*(g (e 2)-g (e 1)) = J (R (R e)) := by
    simp only [J,W,(hR (R e)).1,(hR (R e)).2.1,(hR (R e)).2.2,(hR e).1,(hR e).2.1,(hR e).2.2]
  rw [Finset.sum_add_distrib]
  simp only [hbo]
  rw [show (∑ e, J (R (R e))) = ∑ e, J e from Equiv.sum_comp (R.trans R) J]
  have hterm (e : Equiv.Perm (Fin 3)) :
      (κ*W e*f (e 1)*(g (e 0)-g (e 1)) + J e) -
      κ*W e*(f (e 0)-f (e 1))*(g (e 1)-g (e 2)) = -κ*V e := by
    dsimp only [J,V,D]
    ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  change (∑ e, ((κ*W e*f (e 1)*(g (e 0)-g (e 1)) + J e) -
    κ*W e*(f (e 0)-f (e 1))*(g (e 1)-g (e 2)))) = _
  simp only [hterm,← Finset.mul_sum,hV,mul_zero]

end
end WindowMerge
