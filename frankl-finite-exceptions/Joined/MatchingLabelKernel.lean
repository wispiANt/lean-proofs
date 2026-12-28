module

public import Joined.MatchingLabelOutcomes

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The coin weights aggregated by the resulting label permutation.
The list representation retains all independent coin outcomes. -/
noncomputable def matchingLabelWeight {n : ℕ} (p : ℝ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  open Classical in
  ((matchingNoiseOutcomes p ((consecutiveMatching n π).map (fun e =>
    Equiv.swap e.val.1 e.val.2))).map (fun x => if x.1 = σ then x.2 else 0)).sum

/-- Expectations under the aggregated weights equal the original
independent-swap expectations. -/
theorem matching_label_weight_expectation {n : ℕ} {R : Type*} [Semiring R] [Algebra ℝ R]
    (p : ℝ) (π : Equiv.Perm (Fin n)) (F : Equiv.Perm (Fin n) → R) :
    (∑ σ, algebraMap ℝ R (matchingLabelWeight p π σ)*F σ) =
      ((matchingNoiseOutcomes p ((consecutiveMatching n π).map (fun e =>
        Equiv.swap e.val.1 e.val.2))).map (fun x => algebraMap ℝ R x.2*F x.1)).sum := by
  classical
  unfold matchingLabelWeight
  induction matchingNoiseOutcomes p ((consecutiveMatching n π).map (fun e =>
      Equiv.swap e.val.1 e.val.2)) with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,map_add,add_mul,sum_add_distrib,ih]
    have H (σ : Equiv.Perm (Fin n)) :
        (algebraMap ℝ R) (if x.1 = σ then x.2 else 0)*F σ =
          if σ = x.1 then (algebraMap ℝ R) x.2*F σ else 0 := by
      by_cases h : σ = x.1
      · simp [h]
      · simp [h,Ne.symm h]
    simp only [H,sum_ite_eq',mem_univ,if_true]

/-- The aggregated label noise is a probability law. -/
theorem matching_label_weight_probability {n : ℕ} (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (π : Equiv.Perm (Fin n)) :
    (∀ σ, 0 ≤ matchingLabelWeight p π σ) ∧ (∑ σ, matchingLabelWeight p π σ) = 1 := by
  classical
  let L := (consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2)
  obtain ⟨hL,hTotal⟩ := matching_noise_outcomes_probability p hp L
  constructor
  · intro σ
    unfold matchingLabelWeight
    apply List.sum_nonneg
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    split_ifs
    · exact hL x hx
    · exact le_rfl
  · have H := matching_label_weight_expectation p π (fun _ => (1 : ℝ))
    simp only [Algebra.algebraMap_self,RingHom.id_apply,mul_one] at H
    exact H.trans hTotal

end WindowRanks
