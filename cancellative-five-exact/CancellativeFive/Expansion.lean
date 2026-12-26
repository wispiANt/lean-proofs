module

public import CancellativeFive.Incidence16
public import CancellativeFive.Tables

@[expose] public section

/-! Stationary expansion near the uniform vector.

For a family `G` of 5-sets and `u : V → ℝ`, `H_j = ∑_{E∈G} e_j(u|_E)`. Then
`∑_E ∏_E (1+u) = ∑_j H_j` and `∑_E ∑_{i∈E} uᵢ ∏_{E∖i}(1+u) = ∑_j j H_j`. At a
minimal-support maximiser with `u = t x − 1` the second sum vanishes by
stationarity, giving `t⁵ λ = m + H₁/2 − H₃/2 − H₄ − 3H₅/2`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Incidence

open Finset

variable {V : Type*} [DecidableEq V]

/-- The derivative of `∏ (1 + z uᵢ)` at `z = 1`, as a sum over subsets. -/
theorem deriv_powerset (E : Finset V) (u : V → ℝ) :
    ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = ∑ t ∈ E.powerset, (t.card : ℝ) * ∏ i ∈ t, u i := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert a E ha ih =>
    rw [sum_insert ha, erase_insert ha, powerset_insert, sum_union, sum_image]
    · have e : ∀ i ∈ E, u i * ∏ k ∈ (insert a E).erase i, (1 + u k)
          = (1 + u a) * (u i * ∏ k ∈ E.erase i, (1 + u k)) := by
        intro i hi
        have hai : a ≠ i := fun h => ha (h ▸ hi)
        rw [erase_insert_of_ne hai, prod_insert (fun h => ha (mem_of_mem_erase h))]
        ring
      rw [sum_congr rfl e, ← mul_sum, ih]
      have e2 : ∀ t ∈ E.powerset, ((insert a t).card : ℝ) * ∏ i ∈ insert a t, u i
          = u a * ((t.card : ℝ) * ∏ i ∈ t, u i) + u a * ∏ i ∈ t, u i := by
        intro t ht
        have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
        rw [card_insert_of_notMem hat, prod_insert hat]
        push_cast; ring
      rw [sum_congr rfl e2, sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add]
      ring
    · intro t ht t' ht' e
      have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
      have hat' : a ∉ t' := fun h => ha (mem_powerset.mp ht' h)
      rw [← erase_insert hat, e, erase_insert hat']
    · rw [disjoint_left]; intro t ht ht'
      obtain ⟨s, -, rfl⟩ := mem_image.mp ht'
      exact ha (mem_powerset.mp ht (mem_insert_self a s))

/-- The layer sums `H_j = ∑_{E ∈ G} e_j(u|_E)`. -/
def Hj (G : Finset (Finset V)) (u : V → ℝ) (j : ℕ) : ℝ :=
  ∑ E ∈ G, ∑ t ∈ E.powersetCard j, ∏ i ∈ t, u i

theorem powerset_layers {E : Finset V} (hE : E.card = 5) (f : Finset V → ℝ) :
    ∑ t ∈ E.powerset, f t = ∑ j ∈ range 6, ∑ t ∈ E.powersetCard j, f t := by
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range 6) (fun t ht => by
    rw [mem_range]; have := card_le_card (mem_powerset.mp ht); omega) f]
  refine sum_congr rfl fun j _ => ?_
  rw [powersetCard_eq_filter]

theorem layers_prod {G : Finset (Finset V)} (h5 : ∀ E ∈ G, E.card = 5) (u : V → ℝ) :
    ∑ E ∈ G, ∏ i ∈ E, (1 + u i) = ∑ j ∈ range 6, Hj G u j := by
  unfold Hj
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  rw [prod_one_add, powerset_layers (h5 E hE)]

theorem layers_deriv {G : Finset (Finset V)} (h5 : ∀ E ∈ G, E.card = 5) (u : V → ℝ) :
    ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = ∑ j ∈ range 6, (j : ℝ) * Hj G u j := by
  unfold Hj
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  rw [deriv_powerset, powerset_layers (h5 E hE)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t ht => ?_
  rw [(mem_powersetCard.mp ht).2]

/-- **Stationary expansion.** -/
theorem expansion {G : Finset (Finset V)} (h5 : ∀ E ∈ G, E.card = 5) (u : V → ℝ)
    (hst : ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0) :
    ∑ E ∈ G, ∏ i ∈ E, (1 + u i)
      = G.card + Hj G u 1 / 2 - Hj G u 3 / 2 - Hj G u 4 - 3 * Hj G u 5 / 2 := by
  rw [layers_prod h5]
  rw [layers_deriv h5] at hst
  have h0 : Hj G u 0 = G.card := by simp [Hj]
  simp only [sum_range_succ, sum_range_zero] at hst ⊢
  rw [h0]
  push_cast at hst
  linarith

section Max

open CancellativeFive.Weighted

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem dpoly_inSupp {H : Finset (Finset W)} {x : W → ℝ} {i : W} (hi : i ∈ supp x) :
    dpoly (inSupp H x) x i = dpoly H x i := by
  unfold dpoly inSupp
  rw [filter_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun E _ => ?_
  by_cases hiE : i ∈ E
  · by_cases hs : E ⊆ supp x
    · simp [hiE, hs]
    · simp only [hiE, hs, ite_true]
      obtain ⟨k, hk, hk'⟩ := not_subset.mp hs
      have x0 : x k = 0 := by
        by_contra h; exact hk' (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hki : k ≠ i := fun e => hk' (e ▸ hi)
      exact (prod_eq_zero (mem_erase.mpr ⟨hki, hk⟩) x0).symm
  · simp [hiE]

theorem dpoly_inSupp_out {H : Finset (Finset W)} {x : W → ℝ} {i : W} (hi : i ∉ supp x) :
    dpoly (inSupp H x) x i = 0 := by
  unfold dpoly inSupp
  apply sum_eq_zero
  intro E hE
  rw [mem_filter, mem_filter] at hE
  exact absurd (hE.1.2 hE.2) hi

/-- **Stationary expansion at the maximiser**, with `u = t x − 1` and edges inside
the support: `t⁵ λ = m + H₁/2 − H₃/2 − H₄ − 3H₅/2`. -/
theorem expansion_max {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x) :
    ((supp x).card : ℝ) ^ 5 * poly H x
      = (inSupp H x).card + Hj (inSupp H x) (fun i => (supp x).card * x i - 1) 1 / 2
        - Hj (inSupp H x) (fun i => (supp x).card * x i - 1) 3 / 2
        - Hj (inSupp H x) (fun i => (supp x).card * x i - 1) 4
        - 3 * Hj (inSupp H x) (fun i => (supp x).card * x i - 1) 5 / 2 := by
  set t : ℝ := ((supp x).card : ℝ) with ht
  set G := inSupp H x with hG
  set u : W → ℝ := fun i => t * x i - 1 with hu
  have h5 : ∀ E ∈ G, E.card = 5 := fun E hE => hc.1 E (mem_filter.mp hE).1
  have one : ∀ i, 1 + u i = t * x i := fun i => by simp only [hu]; ring
  have key := expansion h5 u ?_
  · rw [← key]
    simp only [one]
    rw [← poly_inSupp_eq H x]
    unfold poly
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    rw [prod_mul_distrib, prod_const, h5 E hE]
  · simp only [one]
    have e : ∀ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (t * x k)
        = t ^ 4 * ∑ i ∈ E, u i * ∏ k ∈ E.erase i, x k := by
      intro E hE
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [prod_mul_distrib, prod_const, card_erase_of_mem hi, h5 E hE]
      ring
    rw [sum_congr rfl e, ← mul_sum]
    have swap : ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, x k = ∑ i, u i * dpoly G x i := by
      unfold dpoly
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun E _ => ?_
      rw [← sum_filter]
      congr 1
      ext i; simp
    rw [swap]
    have st := (stationary hc.1 hx.1).1
    have e2 : ∀ i, u i * dpoly G x i = if i ∈ supp x then u i * (5 * poly H x) else 0 := by
      intro i
      split_ifs with h
      · rw [hG, dpoly_inSupp h, st i h]
      · rw [hG, dpoly_inSupp_out h, mul_zero]
    rw [sum_congr rfl fun i _ => e2 i, ← sum_filter, ← sum_mul]
    have : ∑ i ∈ univ.filter (· ∈ supp x), u i = 0 := by
      have f : univ.filter (· ∈ supp x) = supp x := by ext; simp
      rw [f, hu]
      simp only
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      have := sum_supp x id rfl
      simp only [id] at this
      rw [this, hx.1.1.2, mul_one]
      ring
    rw [this]; ring

end Max

end CancellativeFive.Incidence
