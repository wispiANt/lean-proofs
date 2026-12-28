module

public import Mathlib.Order.Interval.Set.ProjIcc
public import Joined.WindowMerge.ForwardBernoulli
public import Joined.WindowMerge.ForwardOrientationBound

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Fintype α] [DecidableEq α] [Nonempty (PoolPositions K I O ≃ α)]

/-- The mean squared error of forward exchanges at a fixed set of marked
slots. Each orientation uses its own independent Bernoulli law. -/
def forwardPoolEnergy (S : Finset (Fin K)) (v g : α → ℝ) (c m : ℝ) : ℝ :=
  let P (p : PoolPositions K I O ≃ α) (j : S) :=
    Set.projIcc 0 1 zero_le_one (c*max (poolSlot v j.val.val p) 0)
  referenceMean (fun p : PoolPositions K I O ≃ α =>
    ∫ b : S → Bool, ((∑ j : S, if b j = true then poolSlot g j.val.val p else 0)-m)^2
      ∂(Measure.pi (fun j => bernoulliMeasure true false (P p j))))

/-- The triangle estimate for squared forward error separates a deterministic
shift in its center from the conditional exchange fluctuations. -/
theorem forward_pool_energy_recenter (S : Finset (Fin K)) (v g : α → ℝ) (c m b : ℝ) :
    forwardPoolEnergy (I := I) (O := O) S v g c m ≤
      2*forwardPoolEnergy (I := I) (O := O) S v g c b + 2*(b-m)^2 := by
  let P (p : PoolPositions K I O ≃ α) (j : S) :=
    Set.projIcc 0 1 zero_le_one (c*max (poolSlot v j.val.val p) 0)
  let ν (p : PoolPositions K I O ≃ α) :=
    Measure.pi (fun j : S => bernoulliMeasure true false (P p j))
  let D (p : PoolPositions K I O ≃ α) (w : S → Bool) :=
    ∑ j : S, if w j = true then poolSlot g j.val.val p else 0
  let E (x : ℝ) (p : PoolPositions K I O ≃ α) := ∫ w, (D p w-x)^2 ∂ν p
  have h (p : PoolPositions K I O ≃ α) :
      E m p ≤ 2*E b p + 2*(b-m)^2 := by
    have hlocal (w : S → Bool) :
        (D p w-m)^2 ≤ 2*(D p w-b)^2 + 2*(b-m)^2 := by
      nlinarith [sq_nonneg (D p w-b-(b-m))]
    calc
      _ ≤ ∫ w, 2*(D p w-b)^2 + 2*(b-m)^2 ∂ν p :=
        integral_mono Integrable.of_finite Integrable.of_finite hlocal
      _ = _ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const]
        simp [E, ν]
  have hr : referenceMean (E m) ≤ referenceMean (fun p => 2*E b p+2*(b-m)^2) := by
    change (∑ p, (1 : ℝ)*E m p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ) ≤
      (∑ p, (1 : ℝ)*(2*E b p+2*(b-m)^2))/(Fintype.card (PoolPositions K I O ≃ α) : ℝ)
    simp only [one_mul]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)
  have hfun : (fun p => 2*E b p+2*(b-m)^2) = (2 : ℝ) • E b + (fun _ => 2*(b-m)^2) := rfl
  have hconst (x : ℝ) : referenceMean (fun _ : PoolPositions K I O ≃ α => x) = x := by
    change (∑ _ : PoolPositions K I O ≃ α, (1 : ℝ)*x) /
      (Fintype.card (PoolPositions K I O ≃ α) : ℝ) = x
    simp
  rw [hfun, map_add, map_smul, smul_eq_mul, hconst] at hr
  exact hr

end
end WindowMerge
