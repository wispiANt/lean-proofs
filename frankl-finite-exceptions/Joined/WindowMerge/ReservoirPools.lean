module

public import Joined.WindowMerge.OrderedReservoir
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O Λ : Type*}
variable [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [DecidableEq Λ]

/-- Evaluate the pair tilt of a pool using its ordering within a reservoir. -/
def orderedPoolGap (v : Λ → ℝ) (j : ℕ) (p : PoolPositions K I O → Λ) : ℝ :=
  if h : j < K then
    v (p (Sum.inl (Sum.inl ⟨j, h⟩))) - v (p (Sum.inr (Sum.inl ⟨j, h⟩))) else 0

/-- A reset-count pool test with the density integrated over its private count. -/
def orderedResetPoolTest (v : Λ → ℝ) (l t : ℝ) (f : Finset Λ → ℝ)
    (p : PoolPositions K I O → Λ) : ℝ :=
  f (Finset.univ.image (p ∘ Sum.inl)) *
    ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      ∏ j ∈ Finset.range n.val, (1+(t/l)*orderedPoolGap v j p)

/-- The reset-count density has mass one for every reservoir
of the correct size. -/
theorem ordered_reset_pool_test_one
    (v : Λ → ℝ) (l t : ℝ) (U : Finset Λ) (hK : ⌊l+l⌋₊ ≤ K)
    [Nonempty (PoolPositions K I O ≃ U)] :
    orderedReservoirMean U (orderedResetPoolTest (K := K) (I := I) (O := O) v l t (fun _ => 1)) = 1 := by
  let P := PoolPositions K I O
  let E := P ≃ U
  have hDavg (n : Fin (⌊l+l⌋₊+1)) :
      (𝔼 e : E, ∏ j ∈ Finset.range n.val,
        (1+(t/l)*orderedPoolGap v j (fun i => (e i : Λ)))) = 1 := by
    rw [Fintype.expect_eq_sum_div_card]
    simpa only [poolExpect, LinearMap.coe_mk, AddHom.coe_mk, one_mul, Finset.prod_apply,
      Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, orderedPoolGap, poolSlot, P, E] using
      (tilted_pool_density_mass (K := K) (I := I) (O := O)
        (fun i : U => v i.val) (t/l) n.val ((Nat.le_of_lt_succ n.isLt).trans hK))
  simp only [orderedReservoirMean, orderedResetPoolTest, one_mul]
  change (𝔼 e : E, ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
    ∏ j ∈ Finset.range n.val, (1+(t/l)*orderedPoolGap v j (fun i => (e i : Λ)))) = 1
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, hDavg, mul_one]
  rw [reset_count_mass_sum]

/-- Inside a fixed reservoir the reset-count test has the same normalization as
the original single-pool experiment. -/
theorem ordered_reset_pool_test_range
    (v : Λ → ℝ) (l t : ℝ) (f : Finset Λ → ℝ) (U : Finset Λ)
    (hl : 0 < l) (ht : |t| ≤ l) (hK : ⌊l+l⌋₊ ≤ K)
    (hf : ∀ T, f T ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i j, |v i-v j| ≤ 1) :
    orderedReservoirMean U (orderedResetPoolTest (K := K) (I := I) (O := O) v l t f) ∈
      Set.Icc (0:ℝ) 1 := by
  classical
  let P := PoolPositions K I O
  let E := P ≃ U
  let D (p : P → Λ) := ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
    ∏ j ∈ Finset.range n.val, (1+(t/l)*orderedPoolGap v j p)
  have hD (p : P → Λ) : 0 ≤ D p := by
    apply Finset.sum_nonneg
    intro n _
    refine mul_nonneg (reset_count_mass_nonneg l hl.le n) (Finset.prod_nonneg fun j _ => ?_)
    have hx : |orderedPoolGap v j p| ≤ 1 := by
      unfold orderedPoolGap
      split
      · exact hv _ _
      · simp
    have ht' : |t/l| ≤ 1 := by rwa [abs_div, abs_of_pos hl, div_le_one hl]
    have h := (mul_le_mul ht' hx (abs_nonneg _) zero_le_one)
    rw [← abs_mul, one_mul] at h
    linarith only [(abs_le.mp h).1]
  change (𝔼 e : E, f (Finset.univ.image ((fun i => (e i : Λ)) ∘ Sum.inl)) *
    D (fun i => (e i : Λ))) ∈ Set.Icc (0:ℝ) 1
  refine ⟨Finset.expect_nonneg (fun e _ => mul_nonneg (hf _).1 (hD _)), ?_⟩
  have hp :
      (𝔼 e : E, f (Finset.univ.image ((fun i => (e i : Λ)) ∘ Sum.inl)) *
        D (fun i => (e i : Λ))) ≤ 𝔼 e : E, D (fun i => (e i : Λ)) :=
    Finset.expect_le_expect (fun e _ => mul_le_of_le_one_left (hD _) (hf _).2)
  refine hp.trans ?_
  cases isEmpty_or_nonempty E with
  | inl h =>
    let _ := h
    simp
  | inr h =>
    simpa only [orderedReservoirMean, orderedResetPoolTest, one_mul, D, E, P] using
      (ordered_reset_pool_test_one (K := K) (I := I) (O := O) v l t U hK).le

end
end WindowMerge
