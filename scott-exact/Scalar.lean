module

public import Dominate

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours

/-- The remaining problem has only real functions, natural indices,
and one-dimensional Stieltjes integrals. The late rate is divided by
a before the sum over the a possible distinguished vertices. -/
def ScalarBound (r : ℕ) : Prop :=
  ∃ (C : Clock r) (R : ℝ → ℝ) (z : Prices) (d : ℕ → ℕ → ℝ),
    ∃ shape : Shape C R z,
    (∀ p ∈ Set.Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p)) ∧
    (∀ j (hj : j < r-1), ∀ a, 1 ≤ a → a ≤ j+1 →
      C.PairLimit a (shape.reg j hj) (division (endCost C R z) a (j+1)) (d a (j+1))) ∧
    (∀ a, 1 ≤ a → a ≤ r-1 →
      (∑ b ∈ range (r-1-a+1), ((r-1-a).choose b : ℝ) * (a * d a (a+b))) ≤ 127/128)

theorem residual_of_scalar {r : ℕ} (h : ScalarBound r) : ResidualBound r := by
  obtain ⟨C,R,z,d,shape,hd,hK,hp,htot⟩ := h
  let E := startCost C R z
  let H := endCost C R z
  have lim : Limits C E H d :=
    ⟨shape.reg,fun j _ hj => shape.price_nn j hj,
      fun j hj a ha hk => hp j hj a ha hk,htot⟩
  refine ⟨C,R,z,hd,shape.nn,hK,?_⟩
  intro V _ _ T w ht hw _ π hπ U hu
  let L := (T.biUnion id).toList
  have hb (S) (hs : S ∈ T) := account_bound hπ hw lim hs (ht S hs) (ht U hu) L
  refine ⟨fun t => ∑ S ∈ T, account C T w π U L E H S t,
    integrable_finsetSum _ (fun S hs => (hb S hs).1),
    fun t => shape.dominate hπ hw (ht U hu) L t,?_⟩
  rw [integral_finsetSum _ (fun S hs => (hb S hs).1),sum_filter]
  exact sum_le_sum fun S hs => (hb S hs).2

end TwoColours
