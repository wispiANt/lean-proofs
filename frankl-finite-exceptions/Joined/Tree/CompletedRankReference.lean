module

public import Joined.Tree.CompletedRankBottom
public import Joined.Tree.DiscreteGreedyMean

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

private theorem product_indicator_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ x : Ω×Ω, if P x.1 ∧ Q x.2 then w x.1*w x.2 else 0) =
      (∑ x, if P x then w x else 0)*(∑ x, if Q x then w x else 0) := by
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by by_cases hx : P x <;> by_cases hy : Q y <;> simp [hx,hy]

set_option maxHeartbeats 600000 in
/-- The shared-order law and its independent reference have the correct
rankwise differences at every rank, including the two clip bottoms. -/
theorem completed_capped_reference {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (cap₁ cap₂ : AdjacentRankCap) :
    let Ω := GreedyOrderPair m N
    let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    let W' (x : Ω×Ω) := W x.1*W x.2
    let X (x : Ω) := A.cappedBlock a cap₁ x.1.1 x.2 0 0
    let Y (t : ℤ) (x : Ω) := A.cappedBlock b cap₂ x.1.2 x.2
      (((a*A.K : ℕ) : ℤ)+t).toNat (((a*A.g : ℕ) : ℤ)-t).toNat
    let X' (x : Ω×Ω) := X x.1
    let Z (x : Ω×Ω) := A.cappedBlock b cap₂ x.2.1.2 x.2.2 0 0
    let F := cutoffSurvivalVariance W X
    let G := cutoffSurvivalVariance W' Z
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let D (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y i x then W x else 0
    let H (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y (max (A.lo a) (i-1)) x then W x else 0
    let Q (i j : ℤ) := ∑ x, if i ≤ X' x ∧ j ≤ Z x then W' x else 0
    (∀ j ∈ Icc (A.lo b) (A.hi b), (∑ x, if j ≤ Y (A.lo a) x then W x else 0) =
      ∑ x, if j ≤ Z x then W' x else 0) ∧
    ∀ i ∈ Icc (A.lo a) (A.hi a), ∀ j ∈ Icc (A.lo b) (A.hi b),
      D i j ≤ Q i j ∧
      |D i j-H i j| ≤ C*Real.sqrt (F i)*Real.sqrt (G j) ∧
      |D i j-H i j| ≤ C*(F i)^(129/256 : ℝ)*(G j)^(127/256 : ℝ) ∧
      |D i j-H i j| ≤ C*(G j)^(129/256 : ℝ)*(F i)^(127/256 : ℝ) := by
  intro Ω W W' X Y X' Z F G C D H Q
  let p := A.cappedSurvival a cap₁
  let q := A.cappedSurvival b cap₂
  let J := A.cappedJoint a b cap₁ cap₂
  have h1 : ∑ x, W x = 1 := by
    simpa only [W,pairedCapWeight,univ_product_univ,card_univ] using
      (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).2
  have hm (i j : ℤ) := completed_capped_survival_paired A a b cap₁ cap₂ i j
  have hFm (i : ℤ) : F i = p i*(1-p i) := by
    unfold F cutoffSurvivalVariance
    exact congrArg (fun p : ℝ => p*(1-p)) (hm i 0).1
  have hZ (j : ℤ) : (∑ x, if j ≤ Z x then W' x else 0) = q j := by
    have h := product_indicator_sum W (fun _ => True)
      (fun x => j ≤ A.cappedBlock b cap₂ x.1.2 x.2 0 0)
    simp only [true_and,ite_true,h1,one_mul] at h
    exact h.trans (hm 0 j).2
  have hGm (j : ℤ) : G j = q j*(1-q j) := by
    unfold G cutoffSurvivalVariance
    exact congrArg (fun p : ℝ => p*(1-p)) (hZ j)
  have hq (i j : ℤ) : Q i j = p i*q j :=
    (product_indicator_sum W (fun x => i ≤ X x)
      (fun x => j ≤ A.cappedBlock b cap₂ x.1.2 x.2 0 0)).trans
      (congrArg₂ (·*·) (hm i j).1 (hm i j).2)
  have hstart (j : ℤ) (hj : j ∈ Icc (A.lo b) (A.hi b)) :
      J (A.lo a) (A.lo a) j = q j :=
    completed_joint_first_bottom A hd hsep hD hrows hLM hMK hMg hI hO cap₁ cap₂ j hj
  constructor
  · intro j hj
    rw [hZ,← hstart j hj]
    simp only [J,CompletedOrderData.cappedJoint,(completed_capped_block_bounds A a cap₁ _ _ 0 0).1,true_and]
    rfl
  intro i hi j hj
  change J i i j ≤ Q i j ∧
    |J i i j-J (max (A.lo a) (i-1)) i j| ≤ C*Real.sqrt (F i)*Real.sqrt (G j) ∧
    |J i i j-J (max (A.lo a) (i-1)) i j| ≤ C*(F i)^(129/256 : ℝ)*(G j)^(127/256 : ℝ) ∧
    |J i i j-J (max (A.lo a) (i-1)) i j| ≤ C*(G j)^(129/256 : ℝ)*(F i)^(127/256 : ℝ)
  rw [hq,hFm,hGm]
  by_cases hi₀ : i = A.lo a
  · subst i
    rw [max_eq_left (by omega : A.lo a-1 ≤ A.lo a),hstart j hj]
    simp [p,completed_capped_bottom_survival,Real.zero_rpow]
  by_cases hj₀ : j = A.lo b
  · subst j
    simp [J,p,completed_joint_second_bottom,q,completed_capped_bottom_survival,Real.zero_rpow]
  have hi' := mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hi).1 (Ne.symm hi₀),(mem_Icc.mp hi).2⟩
  have hj' := mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hj).1 (Ne.symm hj₀),(mem_Icc.mp hj).2⟩
  have hm := completed_actual_rank_bounds A hd hsep hD hσ hτ ha hb hK hab hba hrows hLM
    hMK hMg hI hO hlarge cap₁ cap₂ i j hi' hj'
  rw [max_eq_right (by have := (mem_Ioc.mp hi').1; omega : A.lo a ≤ i-1)]
  refine ⟨hm.1,?_,hm.2.2.1,?_⟩
  · simpa only [Real.sqrt_eq_rpow] using hm.2.1
  · rw [mul_right_comm]
    exact hm.2.2.2

end WindowTree
