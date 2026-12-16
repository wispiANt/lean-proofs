module

public import EK.OperatorTest

@[expose] public section


open Finset EMC EMC.Spec
noncomputable section
namespace EK.Marks
variable {α : Type*} [DecidableEq α] {s : Finset α} {k l : ℕ}

/-- Variance of a function on a slice. -/
def variance {β : Type*} (A : Finset β) (f : β → ℝ) :=
  dot A (fun x => f x - avg A f) (fun x => f x - avg A f)

theorem variance_eq {β : Type*} {A : Finset β} (h : A.Nonempty) (f : β → ℝ) :
    variance A f = dot A f f - (avg A f)^2 := by
  unfold variance
  rw [sub, comm, sub, Operator.const_dot, comm _ (fun _ => avg A f), sub,
    comm _ f (fun _ => avg A f), Operator.const_dot, Operator.const_dot, avg_const h]
  ring

theorem avg_nonneg' {β : Type*} (A : Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg A f := div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

theorem ind_nn (F : Finset (Finset α)) (X : Finset α) : 0 ≤ ind F X := by
  unfold ind; split <;> norm_num

omit [DecidableEq α] in
theorem shift_nn (hk : 1 ≤ k) (hs : 2*k < s.card) :
    0 ≤ MixedScalar.shift s.card k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs' : 2*(k:ℝ) < s.card := by exact_mod_cast hs
  unfold MixedScalar.shift MixedScalar.q₂ MixedScalar.q
  apply div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right
    (div_nonneg (by positivity) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)))) (by norm_num)

set_option maxHeartbeats 500000 in
theorem covariance (hl : l ≤ k) (hk : 1 ≤ k) (hs : 2*k < s.card)
    {f g : Finset α → ℝ} (hf : ∀ X, 0 ≤ f X) (hg : ∀ X, 0 ≤ g X) :
    dot (layer l s) (K k s g) f ≤
      (1+MixedScalar.shift s.card k)*avg (layer l s) f*avg (layer k s) g +
      Real.sqrt (MixedScalar.bound s.card l k ^ 2 *
        (variance (layer l s) f * variance (layer k s) g)) := by
  let u := fun X => f X - avg (layer l s) f
  let v := fun X => g X - avg (layer k s) g
  let w := Operator.mix k l s u
  have hu : avg (layer l s) u = 0 := by
    unfold u
    rw [avg_sub, avg_const (powersetCard_nonempty.mpr (show l ≤ s.card by omega)),sub_self]
  have hw : avg (layer k s) w = 0 := by
    unfold w Operator.mix K
    rw [avg_add,avg_mul_left,avg_disj_marginal s k l (by omega),
      avg_disj_marginal s k (s.card-k) (by omega),
      avg_disj_marginal s (s.card-k) l (by omega),hu]
    ring
  have hc := (Operator.dot_sq (layer k s) w v).trans
    (mul_le_mul_of_nonneg_right (Operator.mix_psd hl hs u hu) (nonneg (layer k s) v))
  rw [mul_assoc] at hc
  have hcs := Real.le_sqrt_of_sq_le hc
  rw [comm] at hcs
  unfold v at hcs
  rw [sub, Operator.const_dot, hw, mul_zero, sub_zero, comm, show w = Operator.mix k l s u from rfl,
    ← Operator.adj_mix, comm] at hcs
  unfold u at hcs
  rw [sub, Operator.const_dot, Operator.mix_mean hl hs, comm] at hcs
  have hkg : dot (layer l s) (K k s g) f ≤
      dot (layer l s) (Operator.mix k k s g) f := by
    apply avg_mono
    intro X _
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (shift_nn hk hs)
      (avg_nonneg' _ fun Y => avg_nonneg' _ hg))) (hf X)
  unfold variance
  linarith only [hkg,hcs]

end EK.Marks
