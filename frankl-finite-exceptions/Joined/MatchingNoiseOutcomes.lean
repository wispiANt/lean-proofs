module

public import Joined.MatchingNoiseMoment
public import Joined.MatchingNoiseOperator
public import Joined.MatchingPhaseExperiment

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The finite outcomes of independent Bernoulli decisions for the
edges of a matching. Equal resulting permutations can be retained as
separate outcomes, with their individual coin weights. -/
def matchingNoiseOutcomes {Ω : Type*} (p : ℝ) : List (Equiv.Perm Ω) → List (Equiv.Perm Ω × ℝ)
  | [] => [(Equiv.refl Ω,1)]
  | τ :: rest =>
    let L := matchingNoiseOutcomes p rest
    L.map (fun x => (x.1,(1-p)*x.2)) ++ L.map (fun x => (τ.trans x.1,p*x.2))

/-- Each outcome of the independent swap experiment has nonnegative
weight, and the total weight is one. -/
theorem matching_noise_outcomes_probability {Ω : Type*} (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (L : List (Equiv.Perm Ω)) :
    (∀ x ∈ matchingNoiseOutcomes p L, 0 ≤ x.2) ∧
      ((matchingNoiseOutcomes p L).map Prod.snd).sum = 1 := by
  induction L with
  | nil => simp [matchingNoiseOutcomes]
  | cons τ rest ih =>
    simp only [matchingNoiseOutcomes,List.mem_append,List.mem_map,List.map_append,
      List.sum_append,List.map_map,Function.comp_def]
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ := hx
      · exact mul_nonneg (sub_nonneg.mpr hp.2) (ih.1 y hy)
      · exact mul_nonneg hp.1 (ih.1 y hy)
    · have h (a : ℝ) :
          ((matchingNoiseOutcomes p rest).map (fun x => a*x.2)).sum =
            a*((matchingNoiseOutcomes p rest).map Prod.snd).sum := by
        rw [List.sum_map_mul_left]
      rw [h,h,ih.2]
      ring

/-- The complex conditional phase recursion integrates over the same
finite permutations and coin weights as the cutoff perturbation. -/
theorem matching_noise_outcomes_phase {Ω : Type*} (p : ℝ) (L : List (Equiv.Perm Ω))
    (F : Ω → ℂ) (x : Ω) :
    ((matchingNoiseOutcomes p L).map (fun y => (y.2 : ℂ)*F (y.1 x))).sum =
      matchingPhaseAverage p L F x := by
  induction L generalizing x with
  | nil => simp [matchingNoiseOutcomes,matchingPhaseAverage]
  | cons τ rest ih =>
    simp only [matchingNoiseOutcomes,matchingPhaseAverage,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,Complex.ofReal_mul,Equiv.trans_apply,mul_assoc]
    rw [List.sum_map_mul_left,List.sum_map_mul_left,ih,ih]

/-- The squared noise of a real test is its integrated squared
increment over these same finite swap outcomes. -/
theorem matching_noise_outcomes_squared {Ω : Type*} (p : ℝ) (L : List (Equiv.Perm Ω))
    (F : Ω → ℝ) (x : Ω) :
    ((matchingNoiseOutcomes p L).map (fun y => y.2*(F (y.1 x)-F x)^2)).sum =
      matchingNoiseSquaredChange p L F x := by
  have h (G : Ω → ℝ) (z : Ω) :
      ((matchingNoiseOutcomes p L).map (fun y => y.2*G (y.1 z))).sum =
        matchingNoiseAverage p L G z := by
    induction L generalizing z with
    | nil => simp [matchingNoiseOutcomes,matchingNoiseAverage]
    | cons τ rest ih =>
      simp only [matchingNoiseOutcomes,matchingNoiseAverage,List.map_append,List.sum_append,
        List.map_map,Function.comp_def,Equiv.trans_apply,mul_assoc]
      rw [List.sum_map_mul_left,List.sum_map_mul_left,ih,ih]
  exact h (fun y => (F y-F x)^2) x

end WindowRanks
