module

public import Joined.FiniteProductCoordinates

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

private theorem product_nonempty_of_coordinate_nonempty {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq Ω]
    (S : ι → Finset Ω) (hS : ∀ i, (S i).Nonempty) : (Fintype.piFinset S).Nonempty := by
  classical
  choose x hx using hS
  exact ⟨x,Fintype.mem_piFinset.mpr hx⟩

/-- The second moment of an independent sum of finite random
variables is the squared sum of the means plus their variances. -/
theorem finite_product_sum_second_moment {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Ω]
    (S : ι → Finset Ω) (hS : ∀ i, (S i).Nonempty) (F : ι → Ω → ℝ) :
    let μ (i : ι) := 𝔼 x ∈ S i, F i x
    (𝔼 f ∈ Fintype.piFinset S, (∑ i, F i (f i))^2) =
      (∑ i, μ i)^2+∑ i, 𝔼 x ∈ S i, (F i x-μ i)^2 := by
  intro μ
  let T := Fintype.piFinset S
  let C := ∑ i, μ i
  let G (i : ι) (x : Ω) := F i x-μ i
  have hT : T.Nonempty := product_nonempty_of_coordinate_nonempty S hS
  have hμ (i : ι) : (𝔼 x ∈ S i, G i x) = 0 := by
    rw [show (𝔼 x ∈ S i, G i x) = (𝔼 x ∈ S i, (F i x-μ i)) from rfl,
      expect_sub_distrib,expect_const (hS i),sub_self]
  have hSum (f : ι → Ω) : (∑ i, F i (f i)) = C+∑ i, G i (f i) := by
    simp only [C,G,sum_sub_distrib]
    ring
  have hSq (f : ι → Ω) : (∑ i, F i (f i))^2 =
      C^2+(2*C)*(∑ i, G i (f i))+(∑ i, G i (f i))^2 := by
    rw [hSum]
    ring
  have hLinear : (𝔼 f ∈ T, ∑ i, G i (f i)) = 0 := by
    simp only [T,expect_sum_comm,finite_product_expect_coordinate S hS,hμ,sum_const_zero]
  have hQuadratic : (𝔼 f ∈ T, (∑ i, G i (f i))^2) = ∑ i, 𝔼 x ∈ S i, (G i x)^2 := by
    simp only [pow_two,sum_mul,mul_sum,expect_sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · exact finite_product_expect_coordinate S hS i (fun x => G i x*G i x)
    · intro j _ hji
      change (𝔼 f ∈ Fintype.piFinset S, G j (f j)*G i (f i)) = 0
      rw [finite_product_expect_two_coordinates S hS j i hji (fun x y => G j x*G i y)]
      simp only [← mul_expect,hμ,mul_zero,expect_const (hS j)]
  rw [expect_congr (s := T) rfl (fun f _ => hSq f)]
  simp only [expect_add_distrib,expect_const hT,← mul_expect,hLinear,hQuadratic,mul_zero,add_zero]
  rfl

end WindowRanks
