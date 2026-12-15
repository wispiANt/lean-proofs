module

public import Brualdi.Feedback

@[expose] public section

namespace BipartiteFeedback

open Finset

/-- A lower bound on every nonnegative cover gives a feasible fractional packing
of that weight. Empty index sets are allowed. The first index labels constraints
and the second labels objects which may be packed. -/
theorem packing_of_cover_bound {α β : Type*} [Fintype α] [Fintype β]
    (inc : β → α → ℝ) (cap : α → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hc : ∀ e, 0 ≤ cap e)
    (hdual : ∀ L : α → ℝ, (∀ e, 0 ≤ L e) →
      (∀ C, 1 ≤ ∑ e, inc C e * L e) → W ≤ ∑ e, cap e * L e) :
    ∃ w : β → ℝ, (∀ C, 0 ≤ w C) ∧ (∑ C, w C) = W ∧
      ∀ e, (∑ C, w C * inc C e) ≤ cap e := by
  classical
  rcases hW.eq_or_lt with hW | hW
  · exact ⟨fun _ => 0, by simp, by simp [← hW], by simpa using hc⟩
  let p : β → α → ℝ := fun C => W • inc C
  let H := convexHull ℝ (Set.range p)
  have hit : ¬ Disjoint (Set.Iic cap) H := by
    intro hd
    obtain ⟨f, u, v, hlow, huv, hhigh⟩ :=
      geometric_hahn_banach_closed_compact (convex_Iic cap) isClosed_Iic
        (convex_convexHull ℝ (Set.range p)) ((Set.finite_range p).isCompact_convexHull ℝ) hd
    have hu : 0 < u := by
      simpa using hlow 0 (show (0 : α → ℝ) ≤ cap from hc)
    let b (e : α) : α → ℝ := Pi.single e 1
    have hpos (e : α) : 0 ≤ f (b e) := by
      by_contra! hneg
      have hray : (u / f (b e)) • b e ≤ cap := by
        intro i
        have hbi : 0 ≤ b e i := by by_cases he : i = e <;> simp [b, he]
        exact (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonneg_of_nonpos hu.le hneg.le) hbi).trans (hc i)
      have hlt := hlow _ hray
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at hlt
      exact lt_irrefl _ hlt
    let L (e : α) := W * f (b e) / u
    have eval (x : α → ℝ) : (∑ e, x e * L e) = W * f x / u := by
      have hx : (∑ e, x e • b e) = x := by
        ext i
        simp [b, Pi.single_apply]
      have hf : f x = ∑ e, x e * f (b e) := by
        exact (congrArg f hx.symm).trans (by simp [map_sum])
      rw [hf, mul_sum, sum_div]
      exact sum_congr rfl fun e _ => by unfold L; ring
    have hcover (C : β) : 1 ≤ ∑ e, inc C e * L e := by
      have h := huv.trans (hhigh (p C) (subset_convexHull ℝ _ (Set.mem_range_self C)))
      change u < f (W • inc C) at h
      rw [map_smul, smul_eq_mul] at h
      rw [eval, le_div_iff₀ hu, one_mul]
      exact h.le
    have hbound := hdual L (fun e => div_nonneg (mul_nonneg hW.le (hpos e)) hu.le) hcover
    rw [eval, le_div_iff₀ hu] at hbound
    exact (mul_lt_mul_of_pos_left (hlow cap (Set.mem_Iic.mpr le_rfl)) hW).not_ge hbound
  obtain ⟨x, hx, hh⟩ := Set.not_disjoint_iff.mp hit
  change x ≤ cap at hx
  change x ∈ convexHull ℝ (Set.range p) at hh
  rw [convexHull_range_eq_exists_affineCombination] at hh
  obtain ⟨s, w, hw, hsum, hcomb⟩ := hh
  rw [affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
  refine ⟨fun C => if C ∈ s then w C * W else 0, ?_, ?_, ?_⟩
  · intro C
    by_cases hm : C ∈ s
    · simpa [hm] using mul_nonneg (hw C hm) hW.le
    · simp [hm]
  · rw [← sum_filter]
    simp [← sum_mul, hsum]
  · intro e
    have hload := (congrFun hcomb e).le.trans (hx e)
    simp only [ite_mul, zero_mul, ← sum_filter]
    simpa [p, mul_assoc] using hload

variable {r c : ℕ}

/-- A directed simple cycle represented by its set of ordered arcs.
Rotations have the same support and hence use a single packing variable. -/
noncomputable def cycleFamily (P N : Fin c → Finset (Fin r)) :
    Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))) := by
  classical
  exact univ.filter fun S => ∃ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
    2 ≤ n ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
    (∀ k < n, Arc P N (v k) (v (k + 1))) ∧
    S = (range n).image (fun k => (v k, v (k + 1)))

private theorem totalLength_le_all (P N : Fin c → Finset (Fin r))
    (L : ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)) → ℝ) (hL : ∀ e, 0 ≤ L e) :
    totalLength P N (fun u v => L (u,v)) ≤ ∑ e, L e := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  unfold totalLength
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp only [Fintype.sum_sum_type, sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ) (f := fun i x => L (.inl i, .inr x))]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hL _)
    exact sum_le_sum fun x _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hL _
  · refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_sum_type]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => hL _)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hL _

/-- Unit-capacity fractional packing of directed simple cycles, including digons.
No balance hypothesis is required. -/
theorem fractional_cycle_packing (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r)) :
    ∃ w : ↥(cycleFamily P N) → ℝ,
      (∀ C, 0 ≤ w C) ∧
      (∑ C, w C) = max 0
        ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (r : ℝ)) -
          imbalance P N) ∧
      ∀ e, (∑ C, if e ∈ C.val then w C else 0) ≤ 1 := by
  classical
  let inc (C : ↥(cycleFamily P N)) (e : (Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)) : ℝ :=
    if e ∈ C.val then 1 else 0
  let W := max 0
    ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (r : ℝ)) -
      imbalance P N)
  suffices h : ∃ w : ↥(cycleFamily P N) → ℝ,
      (∀ C, 0 ≤ w C) ∧ (∑ C, w C) = W ∧
      ∀ e, (∑ C, w C * inc C e) ≤ 1 by
    simpa [inc, W, mul_ite] using h
  apply packing_of_cover_bound inc (fun _ => 1) W (le_max_left _ _) (fun _ => zero_le_one)
  intro L hL hcover
  simp only [one_mul]
  refine max_le (sum_nonneg fun _ _ => hL _) ?_
  apply le_trans _ (totalLength_le_all P N L hL)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r), mul_comm]
  apply fractional_feedback_bound hr hc P N (fun u v => L (u,v)) (fun _ _ _ => hL _)
  intro n v hn hclose hinj harc
  let f (k : ℕ) := (v k, v (k + 1))
  have hm : (range n).image f ∈ cycleFamily P N := by
    exact mem_filter.mpr ⟨mem_univ _, n, v, hn, hclose, hinj, harc, rfl⟩
  have h := hcover ⟨_, hm⟩
  simp only [inc, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter] at h
  rw [sum_image] at h
  · exact h
  · intro i hi j hj he
    exact hinj (mem_range.mp hi) (mem_range.mp hj) (congrArg Prod.fst he)

end BipartiteFeedback
