module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Joined.RoundingAnchor

@[expose] public section

open Filter Finset
open scoped Topology

namespace WindowRanks

private theorem anchor_normalized_bound (E Q R m U C : ℝ)
    (hm : 0 < m) (hU : 0 < U) (hE : E ≤ U) (hQ : Q ≤ C*U)
    (hSum : 0 ≤ Q+E) (hR : R ≤ E+64*(Q+E)^2/m) :
    R/U ≤ E/U + (64*(C+1)^2)*(U/m) := by
  have hSquare : (Q+E)^2 ≤ ((C+1)*U)^2 :=
    pow_le_pow_left₀ hSum (by linarith only [hE,hQ]) 2
  have hTerm : 64*(Q+E)^2/m ≤ 64*((C+1)*U)^2/m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare (by norm_num)) hm.le
  calc
    _ ≤ (E+64*(Q+E)^2/m)/U := div_le_div_of_nonneg_right hR hU.le
    _ ≤ (E+64*((C+1)*U)^2/m)/U :=
      div_le_div_of_nonneg_right (add_le_add (le_refl E) hTerm) hU.le
    _ = _ := by field_simp [hm.ne',hU.ne']

set_option maxHeartbeats 650000 in
/-- Integrality after finding the pairwise distance bound in one part.
The normalized anchor-centering error vanishes because the
coefficient-energy scale is small relative to the population. -/
theorem integer_distance_limit_of_pair_distance
    {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (c : (i : ℕ) → I i → ℝ) (U : ℕ → ℝ) (C : ℝ)
    (hU : ∀ᶠ i in atTop, 0 < U i)
    (hc : ∀ᶠ i in atTop, ∑ x, c i x = 0)
    (hQ : ∀ᶠ i in atTop, ∑ x, (c i x)^2 ≤ C * U i)
    (hPop : Tendsto (fun i => U i / (Fintype.card (I i) : ℝ)) atTop (𝓝 0))
    (hPair : Tendsto (fun i =>
      ((∑ y, ∑ x, integerDistanceSq (c i x - c i y)) / (Fintype.card (I i) : ℝ)) /
        U i) atTop (𝓝 0)) :
    Tendsto (fun i => (∑ x, integerDistanceSq (c i x)) / U i) atTop (𝓝 0) := by
  let m (i : ℕ) : ℝ := Fintype.card (I i)
  let E (i : ℕ) := (∑ y, ∑ x, integerDistanceSq (c i x - c i y)) / m i
  let Q (i : ℕ) := ∑ x, (c i x)^2
  let R (i : ℕ) := ∑ x, integerDistanceSq (c i x)
  have hLimit : Tendsto (fun i => E i / U i + (64 * (C + 1)^2) * (U i / m i))
      atTop (𝓝 0) := by
    have hp := tendsto_const_nhds (x := (64 * (C + 1)^2)).mul hPop
    simpa using hPair.add hp
  have hUpper : ∀ᶠ i in atTop, R i / U i ≤ E i / U i +
      (64 * (C + 1)^2) * (U i / m i) := by
    have hE := (tendsto_order.mp hPair).2 1 zero_lt_one
    filter_upwards [hU,hc,hQ,hE] with i hUi hci hQi hEi
    have hmi : 0 < m i := by
      change (0 : ℝ) < (Fintype.card (I i) : ℝ)
      exact_mod_cast Fintype.card_pos (α := I i)
    have he : E i ≤ U i := by simpa only [one_mul] using
      ((div_lt_iff₀ hUi).mp hEi).le
    have hQE : 0 ≤ Q i + E i := by
      have hNonneg (x : ℝ) : 0 ≤ integerDistanceSq x := sq_nonneg _
      exact add_nonneg (sum_nonneg fun x _ => sq_nonneg _) <|
        div_nonneg (sum_nonneg fun y _ => sum_nonneg fun x _ => hNonneg _) hmi.le
    have hEst := integer_distance_of_pair_distance (c i) hci
    exact anchor_normalized_bound (E i) (Q i) (R i) (m i) (U i) C hmi hUi he hQi hQE hEst
  have hLower : ∀ᶠ i in atTop, 0 ≤ R i / U i :=
    hU.mono fun i hi => div_nonneg (sum_nonneg fun x _ => sq_nonneg _) hi.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit hLower hUpper

end WindowRanks
