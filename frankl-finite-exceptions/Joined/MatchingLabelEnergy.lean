module

public import Joined.FirstStopSampleMoment
public import Joined.MatchingLabelOutcomes

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Independent disjoint swaps change the coefficient vector by at
most four times the swap probability times its square norm. -/
theorem matching_label_coefficient_energy {n : ℕ} (c : Fin n → ℝ) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (π : Equiv.Perm (Fin n)) :
    let L := (consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2)
    ((matchingNoiseOutcomes p L).map (fun y => y.2*(∑ x, (c (y.1 x)-c x)^2))).sum ≤
      4*p*(∑ x, (c x)^2) := by
  classical
  intro L
  let label := (consecutiveMatchingEmbedding n).trans π.toEmbedding
  let f (e : DistinctLabelPair n) := ∑ x, (c x-c (Equiv.swap e.val.1 e.val.2 x))^2
  have hF (e : DistinctLabelPair n) : f e = 2*(c e.val.1-c e.val.2)^2 := by
    have hX (x : Fin n) : (c x-c (Equiv.swap e.val.1 e.val.2 x))^2 =
        (if x = e.val.1 then (c e.val.1-c e.val.2)^2 else 0) +
        (if x = e.val.2 then (c e.val.2-c e.val.1)^2 else 0) := by
      by_cases h₁ : x = e.val.1
      · subst x
        simp [e.property]
      by_cases h₂ : x = e.val.2
      · subst x
        simp [e.property.symm]
      simp [h₁,h₂,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    simp only [f,hX,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    ring
  have hImg : (∑ i : Fin (n/2), ((c (label (i,false)))^2+(c (label (i,true)))^2)) ≤
      ∑ x, (c x)^2 := by
    calc
      _ = ∑ v : Fin (n/2) × Bool, (c (label v))^2 := by
        rw [← univ_product_univ,sum_product]
        simp only [Fintype.sum_bool,add_comm]
      _ = ∑ x ∈ univ.map label, (c x)^2 := (sum_map univ label (fun x => (c x)^2)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hK : ((consecutiveMatching n π).map f).sum ≤ 4*(∑ x, (c x)^2) := by
    have hPt (i : Fin (n/2)) :
        2*(c (label (i,false))-c (label (i,true)))^2 ≤
          4*((c (label (i,false)))^2+(c (label (i,true)))^2) := by
      nlinarith only [sq_nonneg (c (label (i,false))+c (label (i,true)))]
    change ((List.ofFn _).map f).sum ≤ _
    rw [List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_def,hF]
    exact (sum_le_sum (fun i _ => hPt i)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hImg (by norm_num))
  have H := matching_noise_squared_change_bound p hp L
    (fun τ hτ => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hτ
      exact Equiv.swap_apply_self _ _)
    (consecutive_matching_swaps_commute n π) c
  rw [← show (∑ x, matchingNoiseSquaredChange p L c x) =
      ((matchingNoiseOutcomes p L).map (fun y => y.2*(∑ x, (c (y.1 x)-c x)^2))).sum by
    simp_rw [← matching_noise_outcomes_squared]
    induction (matchingNoiseOutcomes p L) with
    | nil => simp
    | cons y L ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,← mul_sum,ih]]
  refine H.trans ?_
  change p*((L.map (fun τ => ∑ x, (c x-c (τ x))^2)).sum) ≤ _
  simp only [L,List.map_map,Function.comp_def]
  exact (mul_le_mul_of_nonneg_left hK hp.1).trans_eq (by ring)

/-- The actual linear-score noise has bounded energy on a uniform
central slice at the sampling-fraction scale. -/
theorem matching_label_linear_energy {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (c : Fin n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (π : Equiv.Perm (Fin n)) :
    let L := (consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2)
    ((matchingNoiseOutcomes p L).map (fun y => y.2*
      (𝔼 X ∈ slice n k, (∑ x ∈ X, (c (y.1 x)-c x))^2))).sum ≤
        ((k : ℝ)/n)*(4*p*(∑ x, (c x)^2)) := by
  intro L
  let P := matchingNoiseOutcomes p L
  have hP := (matching_noise_outcomes_probability p hp L).1
  have hOne (τ : Equiv.Perm (Fin n)) :
      (𝔼 X ∈ slice n k, (∑ x ∈ X, (c (τ x)-c x))^2) ≤
        ((k : ℝ)/n)*(∑ x, (c (τ x)-c x)^2) := by
    let v x := c (τ x)-c x
    have hv : ∑ x, v x = 0 := by simp only [v,sum_sub_distrib,Equiv.sum_comp,sub_self]
    rw [show (𝔼 X ∈ slice n k, (∑ x ∈ X, (c (τ x)-c x))^2) =
        ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))*(∑ x, (v x)^2) from
      slice_centered_sum_square_mean hk hn v hv]
    have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hn
    have hFrac : 0 ≤ ((k : ℝ)-1)/((n : ℝ)-1) := div_nonneg (by linarith) (by linarith)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
  have hSum (y : Equiv.Perm (Fin n) × ℝ) (hy : y ∈ P) :
      y.2*(𝔼 X ∈ slice n k, (∑ x ∈ X, (c (y.1 x)-c x))^2) ≤
        ((k : ℝ)/n)*(y.2*(∑ x, (c (y.1 x)-c x)^2)) :=
    (mul_le_mul_of_nonneg_left (hOne y.1) (hP y hy)).trans_eq (by ring)
  let f (y : Equiv.Perm (Fin n) × ℝ) := y.2*(𝔼 X ∈ slice n k, (∑ x ∈ X, (c (y.1 x)-c x))^2)
  let g (y : Equiv.Perm (Fin n) × ℝ) := ((k : ℝ)/n)*(y.2*(∑ x, (c (y.1 x)-c x)^2))
  have hMono (A : List (Equiv.Perm (Fin n) × ℝ)) (hA : ∀ a ∈ A, f a ≤ g a) :
      (A.map f).sum ≤ (A.map g).sum := by
    induction A with
    | nil => simp
    | cons y A ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (hA y (List.mem_cons_self)) (ih fun a ha => hA a (List.mem_cons_of_mem _ ha))
  refine (hMono P hSum).trans ?_
  unfold g
  rw [List.sum_map_mul_left]
  exact mul_le_mul_of_nonneg_left (matching_label_coefficient_energy c p hp π) (by positivity)

end WindowRanks
