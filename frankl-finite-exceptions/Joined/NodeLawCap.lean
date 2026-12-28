module

public import Joined.NodeEvalParent
public import Joined.PairCapDistribution

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_law_cap {m N n : ℕ} (A : ArtificialOrder m N n) (F : Row n) (b : ℕ)
    (ν : ℤ → ℝ) :
    let l := A.lo b
    let h := A.hi b
    (∀ i ∈ Icc l h, 0 ≤ ν i) → (∑ i ∈ Icc l h, ν i) = 1 →
    (∀ i ∈ Ioc l h, (∑ j ∈ Icc i h, ν j) ≤
      𝔼 π, if i ≤ nodeRaw A F b π then (1:ℝ) else 0) →
    ∃ p : AdjacentRankCap, nodeEval A F b p (fun i => (i:ℝ)) =
        (∑ i ∈ Icc l h, (i:ℝ)*ν i) ∧
      ∀ t : ℝ, 1 ≤ t → nodeEval A F b p (fun i => |(i:ℝ)|^t) ≤
        ∑ i ∈ Icc l h, ν i*|(i:ℝ)|^t := by
  intro l h hν hu hd
  let Ω := OrderPair m N
  let w (_ : Ω) := (Fintype.card Ω:ℝ)⁻¹
  have hw (f : Ω → ℝ) : (∑ π, w π*f π) = 𝔼 π, f π := by
    unfold w;rw [← mul_sum,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  obtain ⟨k,hk,θ,hθ,_,_,hmean,hm⟩ := pair_cap_distribution w (nodeRaw A F b) ν l h
    (artificial_clip_ordered A b) (fun _ => by unfold w;positivity)
    (by simpa using hw (fun _ => 1)) (fun π =>
      mem_Icc.mpr (lastPassing_bounds (artificial_clip_ordered A b) _))
    hν hu (fun i hi => by rw [hw];exact hd i hi)
  let p : AdjacentRankCap := ⟨(k-l).toNat,θ,hθ⟩
  have he (f : ℤ → ℝ) : nodeEval A F b p f =
      ∑ o : Ω × Bool, w o.1*(if o.2 then θ else 1-θ)*f (min (nodeRaw A F b o.1)
        (k+if o.2 then 1 else 0)) := by
    have hk' : A.lo b + ((k-l).toNat:ℤ) = k := by
      have h := (mem_Icc.mp hk).1
      change l + _ = _;omega
    rw [Fintype.sum_prod_type,sum_comm]
    unfold nodeEval
    refine sum_congr rfl fun d _ => ?_
    simp only [p,artificialCappedBlock,capCoinWeight,hk',nodeRaw,w]
    unfold Ω
    rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun π _ => ?_
    ring
  refine ⟨p,(he _).trans hmean,fun t ht => (he _).trans_le (hm t ht)⟩

end Window.Pairs
