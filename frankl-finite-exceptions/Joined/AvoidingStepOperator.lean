module

public import Joined.AvoidingAdditionMixture
public import Joined.OverlapStatement

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

noncomputable def growOneMean {n : ℕ} (F : Row n → ℝ) (X : Row n) : ℝ :=
  Last.Lev.realExpect Xᶜ (fun x => F (insert x X))

noncomputable def dropOneMean {n : ℕ} (F : Row n → ℝ) (X : Row n) : ℝ :=
  Last.Lev.realExpect X (fun x => F (X.erase x))

noncomputable def avoidingRankMean {n : ℕ} (k : ℕ) (F : Row n → ℝ) (X : Row n) : ℝ :=
  Last.Lev.realExpect (Xᶜ.powersetCard k) F

private theorem rank_lnorm_two {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    lNorm S 2 f = Real.sqrt (𝔼 x ∈ S, (f x)^2) := by
  simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]

private theorem overlap_zero_eq_avoiding {n k : ℕ} (X : Row n) :
    overlapSlice X k 0 = Xᶜ.powersetCard k := by
  ext Y
  simp [overlapSlice,slice,mem_powersetCard,subset_compl_iff_disjoint_left,
    disjoint_iff_inter_eq_empty,inter_comm X Y,and_comm]

/-- In the actual resize kernel for an avoiding row, the defect of a
single grow step is the one-overlap operator times the hit probability. -/
theorem avoiding_grow_defect_operator :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n a k : ℕ), 0 < a → a ≤ 6*(k+1) → k+1 ≤ 6*a →
        5*(a+(k+1)) ≤ 4*n → K₀ ≤ a+(k+1) → ∀ F : Row n → ℝ,
      lNorm (slice n a) 2 (fun X =>
        avoidingRankMean k (growOneMean F) X-avoidingRankMean (k+1) F X) ≤
        C/((a : ℝ)+(k+1 : ℕ))*lNorm (slice n (k+1)) 2 F := by
  obtain ⟨K₀,p₀,C,_,hC,H⟩ := WindowSlices.overlap_operator_target
  refine ⟨K₀,C,hC,?_⟩
  intro n a k ha hab hba hn hK₀ F
  let q := (a : ℝ)/(n-k : ℕ)
  let D (X : Row n) := expectation (overlapSlice X (k+1) 1) F -
    expectation (overlapSlice X (k+1) 0) F
  have hFit : a+(k+1) ≤ n := by omega
  have hQ : q ∈ Set.Icc 0 1 := by
    refine ⟨by dsimp [q]; positivity,?_⟩
    have h₁ : 0 < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
    exact (div_le_one h₁).mpr (by exact_mod_cast (show a ≤ n-k by omega))
  have hDefect (X : Row n) (hX : X ∈ slice n a) :
      avoidingRankMean k (growOneMean F) X-avoidingRankMean (k+1) F X = q*D X := by
    have hc := (mem_powersetCard.mp hX).2
    have hFitX : k < Xᶜ.card := by rw [card_compl,Fintype.card_fin,hc]; omega
    have h := avoiding_uniform_addition_mixture X hFitX F
    dsimp only at h
    rw [hc,single_overlap_insert_expectation] at h
    simp only [D,expectation,← expect_eq_sum_div_card,overlap_zero_eq_avoiding]
    change (𝔼 Y ∈ Xᶜ.powersetCard k, 𝔼 x ∈ Yᶜ, F (insert x Y)) -
      (𝔼 Y ∈ Xᶜ.powersetCard (k+1), F Y) = _
    rw [h]
    dsimp only [q]
    ring
  have hNorm : lNorm (slice n a) 2 (fun X =>
      avoidingRankMean k (growOneMean F) X-avoidingRankMean (k+1) F X) ≤
      lNorm (slice n a) 2 D := by
    rw [rank_lnorm_two,rank_lnorm_two]
    apply Real.sqrt_le_sqrt
    apply expect_le_expect
    intro X hX
    rw [hDefect X hX,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hQ.1 hQ.2)
  exact hNorm.trans ((H n a (k+1) ha (Nat.succ_pos k) hab hba hn hK₀ 2 (by simp)).1 F)

end WindowRanks
