module

public import Joined.MatchingLabelKernel
public import Joined.PairCutoffLaws

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

abbrev PairRoundingOutcome {a : Parameters} (b : Split a) (q : ℕ) :=
  ChainOrders b × ChainOrders b × ChainOrders b × Fin q

def pairRoundingRelabel {a : Parameters} {b : Split a} (o σ : ChainOrders b) : ChainOrders b :=
  (o.1.trans σ.1,o.2.trans σ.2)

noncomputable def pairRoundingOutcomeWeight {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (p : ℝ) (x : PairRoundingOutcome b f.count) : ℝ :=
  let n := (Fintype.card (ChainOrders b) : ℝ)
  f.weight x.2.2.2/n/n*
    (matchingLabelWeight p x.2.1.1 x.2.2.1.1*matchingLabelWeight p x.2.1.2 x.2.2.1.2)

theorem pair_rounding_weight_nonneg {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (x : PairRoundingOutcome b f.count) : 0 ≤ pairRoundingOutcomeWeight f p x := by
  unfold pairRoundingOutcomeWeight
  dsimp only
  exact mul_nonneg (div_nonneg (div_nonneg (hf.1 _) (by positivity)) (by positivity))
    (mul_nonneg ((matching_label_weight_probability p hp _).1 _) ((matching_label_weight_probability p hp _).1 _))

/-- Both cutoff chains have the original law when the same private
choice is held fixed and the labels are perturbed independently. -/
theorem pair_rounding_outcome_marginal {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (F : ChainOrders b → Fin f.count → ℝ) (noisy : Bool) :
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      F (if noisy then pairRoundingRelabel x.1 x.2.2.1 else x.1) x.2.2.2) = f.average F := by
  classical
  let n := (Fintype.card (ChainOrders b) : ℝ)
  have hn : n ≠ 0 := by
    unfold n
    exact_mod_cast Fintype.card_ne_zero (α := ChainOrders b)
  let w (π σ : ChainOrders b) := matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2
  have hW (π : ChainOrders b) : ∑ σ, w π σ = 1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,(matching_label_weight_probability p hp π.2).2,mul_one,
      (matching_label_weight_probability p hp π.1).2]
  have hF (σ : ChainOrders b) (u : Fin f.count) :
      (∑ o : ChainOrders b, F (if noisy then pairRoundingRelabel o σ else o) u) = ∑ o, F o u := by
    cases noisy
    · rfl
    · let E : Equiv.Perm (ChainOrders b) :=
        { toFun := fun o => pairRoundingRelabel o σ
          invFun := fun o => pairRoundingRelabel o (σ.1.symm,σ.2.symm)
          left_inv := by intro o; apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp [pairRoundingRelabel]
          right_inv := by intro o; apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp [pairRoundingRelabel] }
      simp only [if_true]
      exact Equiv.sum_comp E (fun o => F o u)
  let A (π σ : ChainOrders b) (u : Fin f.count) := f.weight u/n/n*w π σ
  let B (o σ : ChainOrders b) (u : Fin f.count) :=
    F (if noisy then pairRoundingRelabel o σ else o) u
  change (∑ x : PairRoundingOutcome b f.count, A x.2.1 x.2.2.1 x.2.2.2*B x.1 x.2.2.1 x.2.2.2) = _
  rw [Fintype.sum_prod_type (α₁ := ChainOrders b) (α₂ := ChainOrders b × ChainOrders b × Fin f.count)]
  simp only [Fintype.sum_prod_type (α₁ := ChainOrders b) (α₂ := ChainOrders b × Fin f.count),
    Fintype.sum_prod_type (α₁ := ChainOrders b) (α₂ := Fin f.count)]
  rw [sum_comm]
  have hExchange (π : ChainOrders b) :
      (∑ o : ChainOrders b, ∑ σ : ChainOrders b, ∑ u, A π σ u*B o σ u) =
      ∑ σ : ChainOrders b, ∑ u, A π σ u*(∑ o : ChainOrders b, F o u) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [← mul_sum,hF]
  simp only [hExchange]
  have hFact (π : ChainOrders b) (σ : ChainOrders b) (u : Fin f.count) :
      A π σ u*(∑ o, F o u) = w π σ*(f.weight u/n/n*(∑ o, F o u)) := by unfold A; ring
  simp only [hFact,← mul_sum,← sum_mul,hW,one_mul]
  unfold PrivateRankTests.average Window.expectation
  simp only [sum_const,card_univ,nsmul_eq_mul]
  conv_rhs => rw [sum_comm,sum_div]
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum]
  change n*((f.weight u/n/n)*(∑ o, F o u)) = _
  field_simp
  dsimp [n]
  ring

theorem pair_rounding_outcome_mass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x) = 1 := by
  have H := pair_rounding_outcome_marginal f p hp (fun _ _ => 1) false
  have hOne : f.average (fun _ _ => 1) = 1 := by
    unfold PrivateRankTests.average
    rw [show ∀ g : ChainOrders b → ℝ, expectation univ g = 𝔼 o, g o from
      fun g => (expect_eq_sum_div_card _ _).symm]
    simp only [mul_one,hf.2.1,expect_const univ_nonempty]
  simpa only [mul_one,hOne] using H

end WindowRanks
