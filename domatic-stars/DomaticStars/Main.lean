module

public import DomaticStars.Numeric
public import DomaticStars.LocalLemma

@[expose] public section

/-! # Theorem 1 -/

namespace DomaticStars
open Finset Real

/-- Union bound for sums of nonnegative weights. -/
lemma sum_biUnion_le' {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {x : α → ℝ} (hx : ∀ a, 0 ≤ x a) :
    ∑ a ∈ s.biUnion t, x a ≤ ∑ i ∈ s, ∑ a ∈ t i, x a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := x)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, x a := sum_nonneg fun a _ => hx a
    linarith

variable {V : Type*} [Fintype V]

/-- **Theorem 1.** -/
theorem exists_disjoint_total_dominating (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hfree : InducedFree (doubleStar r) G)
    (hδ : 4 * (k : ℝ) * max (r : ℝ) (15 + 6 * log k + 2 * log r) ≤ G.minDegree) :
    HasDisjointTotalDominating G k := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set δ := G.minDegree with hδdef
  have hdeg : ∀ v, δ ≤ G.degree v := G.minDegree_le_degree
  obtain ⟨y, hyδ⟩ : ∃ y : ℝ, (δ : ℝ) = 4 * k * y := ⟨δ / (4 * k), by field_simp⟩
  have hmax : max (r : ℝ) (15 + 6 * log k + 2 * log r) ≤ y := by
    rw [hyδ] at hδ
    exact le_of_mul_le_mul_left hδ (by positivity)
  have hy := (le_max_right _ _).trans hmax
  have hry := (le_max_left _ _).trans hmax
  have hlk := log_nonneg hk1
  have hlr := log_nonneg hr1
  have hy15 : 15 ≤ y := by linarith
  have hkr : 4 * (k * r) ≤ δ := by
    have : (4 * (k * r) : ℝ) ≤ δ := by rw [hyδ, mul_assoc]; gcongr
    exact_mod_cast this
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hkr
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨f, hf1, hf2⟩ := exists_partial_colouring (G := G) hδ0 hr hfree hdeg hkr
  -- pending vertices, free neighbourhoods, bad events
  let pend : V → Prop := fun v => ∃ c, ∀ p, G.Adj v p → f p ≠ some c
  let M : V → Finset V := fun v => (G.neighborFinset v).filter fun u => f u = none
  let A : V → Finset (V → Fin k) := fun v => if pend v then missing (M v) else ∅
  let Γ : V → Finset V := fun v => univ.filter fun w => pend w ∧ (M v ∩ M w).Nonempty
  let x : V → ℝ := fun v => exp (-(G.degree v / (4 * k)))
  have hdk : ∀ v, y ≤ G.degree v / (4 * k) := by
    intro v
    rw [le_div_iff₀ (by positivity)]
    have : (δ : ℝ) ≤ G.degree v := by exact_mod_cast hdeg v
    rw [hyδ] at this; linarith
  have hx0 : ∀ v, 0 ≤ x v := fun v => (exp_pos _).le
  have hx3 : ∀ v, x v ≤ 1 / 3 := by
    intro v
    have h1 : 3 ≤ exp (G.degree v / (4 * k) : ℝ) := by
      linarith [add_one_le_exp (G.degree v / (4 * k) : ℝ), hdk v]
    change exp (-_) ≤ _
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  -- total weight of the pending neighbours of a free vertex
  have hσ : ∀ u, f u = none →
      ∑ w ∈ (G.neighborFinset u).filter pend, x w ≤ 1 / (12 * k) := by
    intro u hu
    rw [← sum_fiberwise_of_maps_to (t := range (Fintype.card V)) (g := lev G δ)
      (fun w _ => mem_range.2 (lev_lt G δ w))]
    refine le_trans (sum_le_sum fun i _ => ?_) (sigma_le hk hr hyδ hy (Fintype.card V))
    have hc : (((G.neighborFinset u).filter pend).filter fun w => lev G δ w = i).card
        ≤ k * lS δ r i := by
      have hsub : ((G.neighborFinset u).filter pend).filter (fun w => lev G δ w = i) ⊆
          univ.biUnion fun c : Fin k => (G.neighborFinset u).filter fun x =>
            lev G δ x = i ∧ ∀ p, G.Adj x p → f p ≠ some c := by
        intro w hw
        obtain ⟨h1, h2⟩ := mem_filter.1 hw
        obtain ⟨h3, c, h4⟩ := mem_filter.1 h1
        exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨h3, h2, h4⟩⟩
      calc _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _c : Fin k, lS δ r i := sum_le_sum fun c _ => hf2 u hu c i
        _ = _ := by simp
    calc _ ≤ (((G.neighborFinset u).filter pend).filter fun w => lev G δ w = i).card •
          exp (-(2 ^ i * y)) := by
          refine sum_le_card_nsmul _ _ _ fun w hw => exp_le_exp.2 (neg_le_neg ?_)
          have h1 := le_degree_of_lev G hδ0 w (hdeg w)
          rw [(mem_filter.1 hw).2] at h1
          have h2 : (2 : ℝ) ^ i * δ ≤ G.degree w := by exact_mod_cast h1
          rw [le_div_iff₀ (by positivity)]
          rw [hyδ] at h2; linarith
      _ ≤ _ := by
          rw [nsmul_eq_mul]
          have : ((((G.neighborFinset u).filter pend).filter fun w => lev G δ w = i).card : ℝ)
            ≤ k * lS δ r i := by exact_mod_cast hc
          gcongr
  -- total weight of the events that may depend on `A v`
  have hΓ : ∀ v, ∑ w ∈ Γ v, x w ≤ G.degree v / (12 * k) := by
    intro v
    have hsub : Γ v ⊆ (M v).biUnion fun u => (G.neighborFinset u).filter pend := by
      intro w hw
      obtain ⟨-, h1, u, hu⟩ := mem_filter.1 hw
      obtain ⟨h2, h3⟩ := mem_inter.1 hu
      refine mem_biUnion.2 ⟨u, h2, mem_filter.2 ⟨?_, h1⟩⟩
      exact (G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 (mem_filter.1 h3).1).symm
    have hMc : ((M v).card : ℝ) ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact_mod_cast card_le_card (filter_subset _ _)
    calc _ ≤ ∑ w ∈ (M v).biUnion fun u => (G.neighborFinset u).filter pend, x w :=
          sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hx0 w
      _ ≤ ∑ u ∈ M v, ∑ w ∈ (G.neighborFinset u).filter pend, x w :=
          sum_biUnion_le' _ _ hx0
      _ ≤ (M v).card • (1 / (12 * k : ℝ)) :=
          sum_le_card_nsmul _ _ _ fun u hu => hσ u (mem_filter.1 hu).2
      _ ≤ G.degree v * (1 / (12 * k : ℝ)) := by rw [nsmul_eq_mul]; gcongr
      _ = _ := by ring
  obtain ⟨ω, hω⟩ := exists_avoiding A Γ x hx0 (fun v => by linarith [hx3 v])
    (fun v S hS _ => by
      by_cases hv : pend v
      · refine card_inter_mul_card _ _ (M v : Set V) ?_ ?_
        · simp only [A, hv, ite_true]; exact missing_dependsOnly _
        · intro g h hgh
          simp only [mem_avoid]
          refine forall₂_congr fun w hw => not_congr ?_
          by_cases hpw : pend w
          · simp only [A, hpw, ite_true]
            refine missing_dependsOnly _ g h fun u hu => hgh u fun hu' => ?_
            exact disjoint_left.1 hS hw
              (mem_filter.2 ⟨mem_univ _, hpw, u, mem_inter.2 ⟨hu', hu⟩⟩)
          · simp [A, hpw]
      · simp [A, hv])
    (fun v => by
      by_cases hv : pend v
      swap
      · simp only [A, hv, ite_false, card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (hx0 v)
          (prod_nonneg fun w _ => by linarith [hx3 w])) (Nat.cast_nonneg _)
      simp only [A, hv, ite_true]
      refine (card_missing_le (M v)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      rw [Fintype.card_fin]
      set d : ℝ := (G.degree v : ℝ) with hd
      have hm : d / 2 ≤ (M v).card := by
        have : (G.degree v : ℝ) ≤ 2 * (M v).card := by exact_mod_cast hf1 v
        linarith
      have hprod : exp (-(d / (8 * k))) ≤ ∏ w ∈ Γ v, (1 - x w) := by
        calc _ ≤ exp (∑ w ∈ Γ v, -(3 / 2 * x w)) := by
              refine exp_le_exp.2 ?_
              rw [sum_neg_distrib, ← mul_sum]
              have := hΓ v
              have e : d / (8 * k) = 3 / 2 * (d / (12 * k)) := by ring
              rw [e]; linarith
          _ = ∏ w ∈ Γ v, exp (-(3 / 2 * x w)) := exp_sum _ _
          _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le)
              fun w _ => one_sub_ge_exp (hx0 w) (hx3 w)
      have hkexp : (k : ℝ) ≤ exp (d / (8 * k)) := by
        rw [← log_le_iff_le_exp hk0]
        have := hdk v
        have e : d / (8 * k) = d / (4 * k) / 2 := by ring
        rw [e]; linarith
      calc (k : ℝ) * (1 - 1 / (k : ℝ)) ^ (M v).card
          ≤ exp (d / (8 * k)) * exp (-(d / 2 / k)) := by
            refine mul_le_mul hkexp ((pow_miss_le hk).trans (exp_le_exp.2 ?_)) ?_ (exp_pos _).le
            · gcongr
            · refine pow_nonneg ?_ _
              rw [sub_nonneg, div_le_one hk0]; exact hk1
        _ = x v * exp (-(d / (8 * k))) := by
            rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (hx0 v))
  -- the final colouring
  refine ⟨fun c => univ.filter fun u => (f u).getD (ω u) = c, fun i j hij => ?_, fun c v => ?_⟩
  · exact disjoint_filter.2 fun u _ h1 h2 => hij (h1.symm.trans h2)
  · by_cases hv : pend v
    · have h := hω v
      simp only [A, hv, ite_true, missing, mem_filter, mem_univ, true_and] at h
      push Not at h
      obtain ⟨u, hu, hc⟩ := h c
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      exact ⟨u, by simp [h2, hc], (G.mem_neighborFinset _ _).1 h1⟩
    · simp only [pend, not_exists, not_forall, not_not] at hv
      obtain ⟨p, h1, h2⟩ := hv c
      exact ⟨p, by simp [h2], h1⟩

end DomaticStars
