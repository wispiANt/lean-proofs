module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.PoolDrift
public import Joined.WindowMerge.PoolEventTransfer
public import Joined.WindowMerge.PoolHoeffding
public import Joined.WindowMerge.PoolLaw
public import Joined.WindowMerge.PoolRelativeWindow
public import Joined.WindowMerge.PoolSampling
public import Joined.WindowMerge.PoolSquareBound
public import Joined.WindowMerge.TiltedLinearTail
public import Joined.WindowRepairs.Moments

@[expose] public section

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge
open scoped BigOperators Topology

/-- The Gaussian factor of 12.2(b), with `σ = k(N-k)/(Nd)`. -/
noncomputable def proxy {N : ℕ} (v : Fin N → ℝ) (σ s : ℝ) (U : Row N) : ℝ :=
  Real.exp (-(s*score v U+s^2/2)/σ)

section
variable {K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
  [DecidableEq O] {N : ℕ}

/-- The uniform mass of a pool. -/
noncomputable def poolMass (K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (U : Finset (Fin N)) : ℝ :=
  ∑ p : PoolPositions K I O ≃ Fin N,
    if referencePool p = U then 1/(Fintype.card (PoolPositions K I O ≃ Fin N):ℝ) else 0

/-- The mass of a pool under the law with a fixed number of pairs. -/
noncomputable def poolNum (K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (c : ℝ) (n : ℕ) (U : Finset (Fin N)) : ℝ :=
  ∑ p : PoolPositions K I O ≃ Fin N, if referencePool p = U then
    1/(Fintype.card (PoolPositions K I O ≃ Fin N):ℝ)*∏ i ∈ Finset.range n, (1+c*poolSlot v i p)
    else 0

theorem poolMass_mean [Nonempty (PoolPositions K I O ≃ Fin N)] (g : Finset (Fin N) → ℝ) :
    (∑ U, poolMass K I O U*g U) = rowAvg (K+Fintype.card I) univ g := by
  have he := reference_pool_uniform (K := K) (I := I) (O := O) g
  change (∑ p : PoolPositions K I O ≃ Fin N, g (referencePool p)*1)/
    (Fintype.card (PoolPositions K I O ≃ Fin N):ℝ) = rowAvg (K+Fintype.card I) univ g at he
  rw [← he]
  unfold poolMass
  simp only [sum_mul,ite_mul,zero_mul,mul_one]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum]
  ring

theorem poolNum_zero [Nonempty (PoolPositions K I O ≃ Fin N)] (v : Fin N → ℝ) (c : ℝ) (n : ℕ)
    {U : Finset (Fin N)} (hU : poolMass K I O U = 0) : poolNum K I O v c n U = 0 := by
  have hw : (0:ℝ) < 1/(Fintype.card (PoolPositions K I O ≃ Fin N):ℝ) := by
    have : 0 < Fintype.card (PoolPositions K I O ≃ Fin N) := Fintype.card_pos
    positivity
  refine sum_eq_zero fun p _ => ite_eq_right fun hp => ?_
  have h₃ := single_le_sum (f := fun p : PoolPositions K I O ≃ Fin N => if referencePool p = U then
    1/(Fintype.card (PoolPositions K I O ≃ Fin N):ℝ) else 0) (s := univ) (fun p _ => by
      split_ifs <;> [exact hw.le; exact le_rfl]) (mem_univ p)
  rw [ite_eq_left hp] at h₃
  exact absurd (h₃.trans_eq hU) (not_le.mpr hw)

theorem pool_tilt_sum (v : Fin N → ℝ) {l t : ℝ} (g : Finset (Fin N) → ℝ) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t g =
      ∑ U, g U*∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*poolNum K I O v (t/l) n U := by
  have h₂ := poisson_pool_joint_expectation (K := K) (I := I) (O := O) v l t g
  dsimp only at h₂
  rw [← h₂,Fintype.sum_prod_type]
  have h₃ (U : Finset (Fin N)) : g U*∑ n : Fin (⌊l+l⌋₊+1),
      resetCountMass l n*poolNum K I O v (t/l) n U =
      ∑ n : Fin (⌊l+l⌋₊+1), ∑ p : PoolPositions K I O ≃ Fin N, if referencePool p = U then
        g U*(resetCountMass l n*(1/(Fintype.card (PoolPositions K I O ≃ Fin N):ℝ)*
          ∏ i ∈ Finset.range n.val, (1+t/l*poolSlot v i p))) else 0 := by
    unfold poolNum
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  refine Eq.trans ?_ (sum_congr rfl fun U _ => (h₃ U).symm)
  refine Eq.trans ?_ sum_comm.symm
  refine sum_congr rfl fun n _ => ?_
  refine Eq.trans ?_ sum_comm.symm
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq univ (referencePool p),ite_eq_left (mem_univ _)]
  ring

theorem pool_tilt_density [Nonempty (PoolPositions K I O ≃ Fin N)] (v : Fin N → ℝ) {l t : ℝ}
    (B g : Finset (Fin N) → ℝ) (hB : ∀ U, B U ≠ 0) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t g =
      rowAvg (K+Fintype.card I) univ fun U => g U*(((∑ n : Fin (⌊l+l⌋₊+1),
        resetCountMass l n*poolNum K I O v (t/l) n U)/poolMass K I O U)/B U*B U) := by
  rw [← poolMass_mean (O := O),pool_tilt_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : poolMass K I O U = 0
  · rw [hU]; simp [poolNum_zero v _ _ hU]
  · have := hB U
    field_simp

end

end WindowRepairs
