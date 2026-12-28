module

public import Endpoint
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- Red polynomial after scaling the outside probability by z.
The j's are outside exponents minus one. -/
def poly {ι : Type} (T : Finset ι) (a : ι → ℝ) (j : ι → ℕ) (z : ℝ) :=
  ∑ i ∈ T, a i * z^(j i + 1)

def moment {ι : Type} (T : Finset ι) (a : ι → ℝ) (j : ι → ℕ) :=
  ∑ i ∈ T, (j i : ℝ) * a i

def envelope (n : ℕ) (M A z : ℝ) := z * (A + M * ((z^n - 1) / n))

theorem envelope_bound {ι : Type} (T : Finset ι) (a : ι → ℝ) (j : ι → ℕ)
    {n : ℕ} (hn : 0 < n) (hj : ∀ i ∈ T, j i ≤ n) (ha : ∀ i ∈ T, 0 ≤ a i)
    {z : ℝ} (hz : 0 ≤ z) :
    poly T a j z ≤ envelope n (moment T a j) (∑ i ∈ T, a i) z := by
  have hn' : (0:ℝ) < n := by positivity
  unfold poly envelope moment
  rw [sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h : z^(j i)-1 ≤ (j i:ℝ)*((z^n-1)/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm]
    exact power_chord hz (hj i hi)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hz (ha i hi))]

theorem poly_shrink {ι : Type} (T : Finset ι) (a : ι → ℝ) (j : ι → ℕ)
    (ha : ∀ i ∈ T, 0 ≤ a i) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    poly T a j z ≤ z * ∑ i ∈ T, a i := by
  unfold poly
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm (a i)]
  apply mul_le_mul_of_nonneg_right _ (ha i hi)
  simpa using pow_le_pow_of_le_one hz.1 hz.2 (show 1 ≤ j i+1 by omega)

theorem envelope_cont (n : ℕ) (M A : ℝ) : Continuous (envelope n M A) := by
  unfold envelope
  exact continuous_id.mul (continuous_const.add (continuous_const.mul
    (((continuous_id.pow n).sub continuous_const).div_const _)))

theorem red_secants {n : ℕ} (hn : 0 < n) {M X α L : ℝ}
    (hm : M ≤ n * (1-α)) (hx : 0 < X) (ha : 0 < α) (hl : 1 < L)
    (hf : 1 < envelope n M (1-α) L) :
    ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ 1+t < L ∧
      envelope n M (1+X) (1-s) = 1 ∧ envelope n M (1-α) (1+t) = 1 ∧
      X = s/(1-s) + M*((1-(1-s)^n)/n) ∧
      α = t/(1+t) + M*(((1+t)^n-1)/n) ∧ M ≤ n/(1+t)^(n+1) := by
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by norm_num)
    (envelope_cont n M (1+X)).continuousOn
    (show (1:ℝ) ∈ Set.Ioo _ _ from ⟨by simp [envelope], by simpa [envelope]⟩)
  obtain ⟨w,⟨hw,hw'⟩,he'⟩ := intermediate_value_Ioo hl.le
    (envelope_cont n M (1-α)).continuousOn
    (show (1:ℝ) ∈ Set.Ioo _ _ from ⟨by simp [envelope,ha], hf⟩)
  refine ⟨1-z,w-1,sub_pos.mpr hz',by linarith,sub_pos.mpr hw,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [sub_sub_cancel, add_sub_cancel]
  · linarith
  · exact he
  · exact he'
  · unfold envelope at he
    field_simp at he ⊢
    linarith
  · have hw0 : 0 < w := by linarith
    unfold envelope at he'
    field_simp at he' ⊢
    linarith
  · have hw0 : 0 < w := by linarith
    unfold envelope at he'
    field_simp at he' ⊢
    rw [pow_succ]
    linarith only [he',mul_le_mul_of_nonneg_left hm hw0.le]

end TwoColours
