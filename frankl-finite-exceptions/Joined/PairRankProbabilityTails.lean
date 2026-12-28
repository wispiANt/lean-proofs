module

public import Joined.FirstStopLabelKernel
public import Joined.PairGreedyMidpointTail

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem private_cutoff_markov_twelve {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (t : ℝ) (ht : 0 < t) :
    f.average (fun o u => if t ≤ |(f.cutoff o u : ℝ)| then 1 else 0) ≤
      f.average (fun o u => |(f.cutoff o u : ℝ)|^12)/t^12 := by
  have hPt (x : ℝ) : (if t ≤ |x| then (1 : ℝ) else 0) ≤ |x|^12/t^12 := by
    split_ifs with hx
    · exact (le_div_iff₀ (pow_pos ht _)).mpr (by
        rw [one_mul]
        exact pow_le_pow_left₀ ht.le hx 12)
    · positivity
  unfold PrivateRankTests.average
  have hAvg (g : ChainOrders b → ℝ) : expectation univ g = 𝔼 o, g o :=
    (expect_eq_sum_div_card _ _).symm
  simp only [hAvg]
  calc
    _ ≤ 𝔼 o : ChainOrders b, ∑ u, f.weight u*(|(f.cutoff o u : ℝ)|^12/t^12) :=
      expect_le_expect fun o _ => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hPt (f.cutoff o u)) (hf.1 u)
    _ = _ := by simp only [← mul_div_assoc,← sum_div,← expect_div]

open Classical in
/-- The aggregate survival and deficiency are controlled by two
tails of the original private cutoff, on the actual frozen sets. -/
theorem pair_aggregate_midpoint_tail {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (z s : ℤ) (hs : s ∈ Icc (max (-(M : ℤ)) (z-L)) (min L (z+M)))
    (hsize : (2*(b.K : ℤ)+z).toNat+(2*(b.g : ℤ)-z).toNat = a.d+a.d) :
    let b₀ (j : ℤ) (o : ChainOrders b) (u : Fin f.count) :=
      if (if z > 0 then j ≤ f.cutoff o u else f.cutoff o u < j) then (1 : ℝ) else 0
    let H := 𝔼 A ∈ aggregateRank b z, aggregateTrialPass f z A
    (if z > 0 then H else 1-H) ≤ f.average (b₀ s)+f.average (b₀ (z-s)) := by
  classical
  intro b₀ H
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  have hG := aggregate_trial_greedy_survival f hf hm hM hN z (by omega) (by omega) hsize
  let greedy (u v : Fin f.count) (π : ChainOrders b) := greedyOrderCutoffSum
    (π.1.toEmbedding.trans (rankPairInside b hm))
    (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
    (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
    (fun j X => f.test v j X = true)
  let J (u v : Fin f.count) (π : ChainOrders b) :=
    if (if z > 0 then z ≤ greedy u v π else greedy u v π < z) then (1 : ℝ) else 0
  have hMass : (∑ u, ∑ v, f.weight u*f.weight v) = 1 := by
    simp only [← mul_sum,hf.2.1,mul_one]
  have hJ : (if z > 0 then H else 1-H) = ∑ u, ∑ v, f.weight u*f.weight v*(𝔼 π, J u v π) := by
    by_cases hz : z > 0
    · simp only [if_pos hz,J]
      exact hG
    · simp only [if_neg hz,J]
      change 1-H = _
      have h (u v : Fin f.count) : (𝔼 π, if greedy u v π < z then (1 : ℝ) else 0) =
          1-(𝔼 π, if z ≤ greedy u v π then (1 : ℝ) else 0) := by
        calc
          _ = 𝔼 π : ChainOrders b, (1-(if z ≤ greedy u v π then (1 : ℝ) else 0)) := by
            exact expect_congr rfl (fun π _ => by
              by_cases ho : z ≤ greedy u v π
              · simp [ho,not_lt_of_ge ho]
              · simp [ho,lt_of_not_ge ho])
          _ = _ := by rw [expect_sub_distrib,expect_const univ_nonempty]
      simp only [h,mul_sub,mul_one,sum_sub_distrib,hMass]
      rw [show H = _ from hG]
  have hOne (u v : Fin f.count) :
      (𝔼 π, J u v π) ≤ (𝔼 π, b₀ s π u)+(𝔼 π, b₀ (z-s) π v) := by
    by_cases hz : z > 0
    · simpa only [greedy,J,b₀,if_pos hz,ite_true] using
        pair_greedy_midpoint_tail f hf hm hM hN z s hs u v true
    · simpa only [greedy,J,b₀,if_neg hz,Bool.false_eq_true,ite_false,not_le] using
        pair_greedy_midpoint_tail f hf hm hM hN z s hs u v false
  rw [hJ]
  refine (sum_le_sum (fun u _ => sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (hOne u v) (mul_nonneg (hf.1 u) (hf.1 v))))).trans_eq ?_
  have hAve (j : ℤ) : f.average (b₀ j) = ∑ u, f.weight u*(𝔼 π, b₀ j π u) := by
    unfold PrivateRankTests.average
    rw [show ∀ g : ChainOrders b → ℝ, expectation univ g = 𝔼 o, g o from
      fun g => (expect_eq_sum_div_card _ _).symm,expect_sum_comm]
    simp only [← mul_expect]
  simp only [hAve,mul_add,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro u _
    have H (v : Fin f.count) : f.weight u*f.weight v*(𝔼 π, b₀ s π u) =
        f.weight v*(f.weight u*(𝔼 π, b₀ s π u)) := by ring
    simp only [H,← sum_mul,hf.2.1,one_mul]
  · rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp only [mul_assoc,← sum_mul,hf.2.1,one_mul]

end WindowRanks
