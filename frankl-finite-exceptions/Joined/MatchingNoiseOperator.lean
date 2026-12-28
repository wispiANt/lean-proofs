module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- Compose the conditional averages for independent coins that
apply each selected permutation with probability p. -/
noncomputable def matchingNoiseAverage {Ω : Type*} (p : ℝ) :
    List (Equiv.Perm Ω) → (Ω → ℝ) → Ω → ℝ
  | [], f => f
  | σ :: rest, f => fun x =>
    let g := matchingNoiseAverage p rest f
    (1-p)*g x+p*g (σ x)

private theorem matching_noise_sub {Ω : Type*} (p : ℝ) (xs : List (Equiv.Perm Ω))
    (f g : Ω → ℝ) (x : Ω) :
    matchingNoiseAverage p xs (fun y => f y-g y) x =
      matchingNoiseAverage p xs f x-matchingNoiseAverage p xs g x := by
  induction xs generalizing x with
  | nil => rfl
  | cons σ ys ih =>
    simp only [matchingNoiseAverage,ih]
    ring

private theorem matching_noise_commute {Ω : Type*} (p : ℝ) (xs : List (Equiv.Perm Ω))
    (σ : Equiv.Perm Ω) (h : ∀ τ ∈ xs, ∀ x, σ (τ x) = τ (σ x)) (f : Ω → ℝ) (x : Ω) :
    matchingNoiseAverage p xs (fun y => f (σ y)) x = matchingNoiseAverage p xs f (σ x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons τ ys ih =>
    have h' : ∀ γ ∈ ys, ∀ y, σ (γ y) = γ (σ y) := fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
    simp only [matchingNoiseAverage,ih h',h τ List.mem_cons_self x]

private theorem matching_noise_sq_contract {Ω : Type*} [Fintype Ω]
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) (xs : List (Equiv.Perm Ω)) (f : Ω → ℝ) :
    (∑ x, (matchingNoiseAverage p xs f x)^2) ≤ ∑ x, (f x)^2 := by
  induction xs with
  | nil => exact le_rfl
  | cons σ ys ih =>
    let g := matchingNoiseAverage p ys f
    have H (x : Ω) : ((1-p)*g x+p*g (σ x))^2 ≤ (1-p)*(g x)^2+p*(g (σ x))^2 := by
      nlinarith only [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg (g x-g (σ x)))]
    refine (sum_le_sum (fun x (_ : x ∈ univ) => H x)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp σ (fun x => (g x)^2)]
    have hEq : (1-p)*(∑ x, (g x)^2)+p*(∑ x, (g x)^2) = ∑ x, (g x)^2 := by ring
    rw [hEq]
    exact ih

/-- The noise loss of disjoint swaps is at most the sum of the
individual squared swap differences times half the swap probability.
This form uses unnormalized uniform counting on the row space. -/
theorem matching_noise_inner_loss_bound {Ω : Type*} [Fintype Ω]
    (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (xs : List (Equiv.Perm Ω))
    (hInv : ∀ σ ∈ xs, Function.Involutive σ)
    (hPair : xs.Pairwise (fun σ τ => ∀ x, σ (τ x) = τ (σ x))) (f : Ω → ℝ) :
    (∑ x, f x*(f x-matchingNoiseAverage p xs f x)) ≤
      (p/2)*((xs.map fun σ => ∑ x, (f x-f (σ x))^2).sum) := by
  classical
  induction xs with
  | nil => simp [matchingNoiseAverage]
  | cons σ ys ih =>
    have hinv := hInv σ List.mem_cons_self
    obtain ⟨hcomm,hy⟩ := List.pairwise_cons.mp hPair
    have hyInv τ (ht : τ ∈ ys) := hInv τ (List.mem_cons_of_mem _ ht)
    let g := matchingNoiseAverage p ys f
    let F x := f x-f (σ x)
    have hSym : (∑ x, f x*(g x-g (σ x))) =
        (1/2 : ℝ)*(∑ x, F x * (g x-g (σ x))) := by
      have h₁ : (∑ x, f (σ x)*(g x-g (σ x))) = -(∑ x, f x*(g x-g (σ x))) := by
        calc
          _ = ∑ x, f (σ (σ x))*(g (σ x)-g (σ (σ x))) :=
            (Equiv.sum_comp σ (fun x => f (σ x)*(g x-g (σ x)))).symm
          _ = _ := by
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun x _ => by rw [hinv x]; ring
      simp only [F,sub_mul,sum_sub_distrib,h₁]
      ring
    have hP (x : Ω) : g x-g (σ x) = matchingNoiseAverage p ys F x := by
      rw [matching_noise_sub p ys f (fun y => f (σ y)),matching_noise_commute p ys σ hcomm]
    have hBound : (∑ x, F x*(g x-g (σ x))) ≤ ∑ x, (F x)^2 := by
      simp_rw [hP]
      let Q := ∑ x, (F x)^2
      have hQ : 0 ≤ Q := sum_nonneg fun x _ => sq_nonneg _
      have hcs := sum_mul_sq_le_sq_mul_sq univ F (matchingNoiseAverage p ys F)
      have hcs' := hcs.trans
        (mul_le_mul_of_nonneg_left (matching_noise_sq_contract p hp ys F) hQ)
      exact le_of_abs_le (by
        apply (sq_le_sq₀ (abs_nonneg _) hQ).mp
        rw [sq_abs]
        simpa only [pow_two,Q] using hcs')
    have hEq : (∑ x, f x*(f x-matchingNoiseAverage p (σ :: ys) f x)) =
        (∑ x, f x*(f x-g x)) + p*(∑ x, f x*(g x-g (σ x))) := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by dsimp only [matchingNoiseAverage,g]; ring
    -- Terms are counted once for each coin, including repeated swaps.
    have hx := ih hyInv hy
    rw [hEq,hSym]
    refine (add_le_add hx (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound (by norm_num)) hp.1)).trans ?_
    simp only [List.map_cons,List.sum_cons,F]
    ring_nf
    exact le_rfl

end WindowRanks
