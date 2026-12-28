module

public import Mathlib.Tactic.LinearCombination
public import Joined.WindowMerge.Orientation
public import Joined.WindowMerge.PoolSampling

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

abbrev PoolDriftOrders (K : ℕ) (I O α : Type*) := PoolPositions K I O ≃ α

def referenceMean : ((PoolPositions K I O ≃ α) → ℝ) →ₗ[ℝ] ℝ := poolExpect (fun _ => 1)

theorem reference_mean_reindex (e : Equiv.Perm (PoolDriftOrders K I O α)) (f : PoolDriftOrders K I O α → ℝ) :
    referenceMean f = referenceMean (fun p => f (e p)) := by
  change (∑ p, (1 : ℝ) * f p) / (Fintype.card (PoolDriftOrders K I O α) : ℝ) =
    (∑ p, (1 : ℝ) * f (e p)) / (Fintype.card (PoolDriftOrders K I O α) : ℝ)
  simp only [one_mul]
  rw [Equiv.sum_comp]

private theorem erase_irrelevant_slot (v : α → ℝ) (c : ℝ) (s : Finset ℕ)
    (w : PoolDriftOrders K I O α → ℝ) (j : Fin K) (hj : j.val ∈ s)
    (hstay : ∀ p, w ((pairSwap j).trans p) = w p) :
    referenceMean (fun p => w p * ∏ i ∈ s, (1 + c * poolSlot v i p)) =
      referenceMean (fun p => w p * ∏ i ∈ s.erase j.val, (1 + c * poolSlot v i p)) := by
  let g (p : PoolDriftOrders K I O α) := w p * ∏ i ∈ s.erase j.val, (1 + c * poolSlot v i p)
  let h (p : PoolDriftOrders K I O α) := g p * (c * poolSlot v j.val p)
  have hh : referenceMean h = 0 := by
    let e : Equiv.Perm (PoolDriftOrders K I O α) :=
      Equiv.equivCongr (pairSwap j).symm (Equiv.refl α)
    have he (p : PoolDriftOrders K I O α) : e p = (pairSwap j).trans p := by ext i; rfl
    have hneg : (fun p => h (e p)) = -h := by
      funext p
      simp only [he, h, g, hstay, Pi.neg_apply]
      have hrest : (∏ i ∈ s.erase j.val, (1 + c * poolSlot v i ((pairSwap j).trans p))) =
          ∏ i ∈ s.erase j.val, (1 + c * poolSlot v i p) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [pairSwap_slot, (Finset.mem_erase.mp hi).1, ite_false]
      rw [hrest]
      simp [pairSwap_slot]
    have hu := reference_mean_reindex e h
    rw [hneg, map_neg] at hu
    linarith
  have hsplit : (fun p : PoolDriftOrders K I O α => w p * ∏ i ∈ s, (1 + c * poolSlot v i p)) = g + h := by
    funext p
    rw [← Finset.prod_erase_mul _ _ hj]
    change _ = g p + h p
    dsimp only [g, h]
    ring
  rw [hsplit, map_add, hh, add_zero]

def positionScore (v : α → ℝ) (i : Fin K ⊕ I) (p : PoolDriftOrders K I O α) : ℝ :=
  v (p (Sum.inl i))

omit [Fintype I] [Fintype O] [Fintype α] [DecidableEq α] in
private theorem positionScore_stay (v : α → ℝ) (i : Fin K ⊕ I) (j : Fin K)
    (hne : i ≠ Sum.inl j) (p : PoolDriftOrders K I O α) :
    positionScore v i ((pairSwap j).trans p) = positionScore v i p := by
  simp [positionScore, pairSwap, Equiv.swap_apply_of_ne_of_ne, hne]

private theorem position_tilt {v : α → ℝ} (c : ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range K) (i : Fin K ⊕ I) :
    referenceMean (fun p : PoolDriftOrders K I O α => positionScore v i p * ∏ j ∈ s, (1 + c * poolSlot v j p)) =
      referenceMean (fun p : PoolDriftOrders K I O α => positionScore v i p *
        (match i with
        | Sum.inl j => if j.val ∈ s then 1 + c * poolSlot v j.val p else 1
        | Sum.inr _ => 1)) := by
  classical
  revert hs
  refine Finset.strongInductionOn s ?_
  intro s ih hs
  by_cases hex : ∃ (j : ℕ) (hj : j ∈ s), i ≠ Sum.inl (⟨j, Finset.mem_range.mp (hs hj)⟩ : Fin K)
  · obtain ⟨j, hj, hj'⟩ := hex
    let jf : Fin K := ⟨j, Finset.mem_range.mp (hs hj)⟩
    rw [erase_irrelevant_slot v c s (positionScore v i) jf hj
      (positionScore_stay v i jf hj')]
    rw [ih (s.erase j) (Finset.erase_ssubset hj) (fun _ hk => hs (Finset.mem_of_mem_erase hk))]
    congr 1
    funext p
    cases i with
    | inl a =>
      have hne : a.val ≠ j := by
        intro h
        exact hj' (congrArg Sum.inl (Fin.ext h))
      simp [Finset.mem_erase, hne]
    | inr a => rfl
  · have hall (j : ℕ) (hj : j ∈ s) : i = Sum.inl (⟨j, Finset.mem_range.mp (hs hj)⟩ : Fin K) := by
      by_contra h
      exact hex ⟨j, hj, h⟩
    cases i with
    | inl a =>
      by_cases ha : a.val ∈ s
      · have heq : s = {a.val} := by
          apply Finset.Subset.antisymm
          · intro j hj
            simpa using (congrArg Fin.val (Sum.inl.inj (hall j hj))).symm
          · simpa using ha
        simp [heq]
      · have heq : s = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j hj
          have h : a.val = j := congrArg Fin.val (Sum.inl.inj (hall j hj))
          exact ha (h.symm ▸ hj)
        simp [heq]
    | inr a =>
      have heq : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact Sum.inr_ne_inl (hall j hj)
      simp [heq]

theorem reference_mean_pos_reindex (e : Equiv.Perm (PoolPositions K I O))
    (g : PoolDriftOrders K I O α → ℝ) : referenceMean g = referenceMean (fun p => g (e.trans p)) := by
  exact reference_mean_reindex (Equiv.equivCongr e.symm (Equiv.refl α)) g

private theorem mean_label_zero (v : α → ℝ) (hv : ∑ a, v a = 0)
    (i : PoolPositions K I O) :
    referenceMean (fun p : PoolDriftOrders K I O α => v (p i)) = 0 := by
  let g (a : PoolPositions K I O) (p : PoolDriftOrders K I O α) := v (p a)
  have hc (a : PoolPositions K I O) : referenceMean (g a) = referenceMean (g i) := by
    simpa [g] using reference_mean_pos_reindex (Equiv.swap a i) (g a)
  have hu : (∑ a, g a) = 0 := by
    funext p
    rw [Finset.sum_apply, Pi.zero_apply, ← hv]
    exact Fintype.sum_equiv p _ _ (fun _ => rfl)
  have hsum : (∑ a, referenceMean (g a)) = 0 := by rw [← map_sum, hu, map_zero]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hn : (Fintype.card (PoolPositions K I O) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  exact (mul_eq_zero.mp hsum).resolve_left hn

private theorem map_two {β : Type*} [DecidableEq β] (a b x y : β)
    (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ e : Equiv.Perm β, e a = x ∧ e b = y := by
  let e := Equiv.swap a x
  have hb : e b ≠ x := e.injective.ne hab.symm |>.trans_eq (by simp [e])
  refine ⟨e.trans (Equiv.swap (e b) y), ?_, by simp⟩
  simp [show e a = x by simp [e], Equiv.swap_apply_of_ne_of_ne hb.symm hxy]

private theorem mean_gap_square [Nonempty (PoolDriftOrders K I O α)]
    (d : ℝ) (v : α → ℝ) (hn : 1 < (Fintype.card α : ℝ))
    (hd : d * ∑ i, (v i)^2 = (Fintype.card α : ℝ) - 1) (hv : ∑ i, v i = 0)
    (a b : PoolPositions K I O) (hab : a ≠ b) :
    referenceMean (fun p : PoolDriftOrders K I O α => (v (p a) - v (p b))^2) = 2/d := by
  let X := PoolPositions K I O
  let g (i j : X) (p : PoolDriftOrders K I O α) := (v (p i) - v (p j))^2
  let m := referenceMean (g a b)
  let N : ℝ := Fintype.card α
  let Q := ∑ x : α, ∑ y ∈ Finset.univ.erase x, (v x - v y)^2
  have hcardN : Fintype.card X = Fintype.card α := Fintype.card_congr (Classical.choice inferInstance : X ≃ α)
  have hc (i j : X) (hij : i ≠ j) : referenceMean (g i j) = m := by
    obtain ⟨e, hei, hej⟩ := map_two i j a b hij hab
    simpa [g, m, hei, hej] using reference_mean_pos_reindex e (g i j)
  have hdiag (i : X) : referenceMean (g i i) = 0 := by
    have h : g i i = 0 := by funext p; simp [g]
    rw [h, map_zero]
  have hsum : (∑ i : X, ∑ j : X, referenceMean (g i j)) = N * (N-1) * m := by
    have hrow (i : X) : (∑ j, referenceMean (g i j)) = (N-1) * m := by
      rw [← Finset.sum_erase_add Finset.univ (fun j => referenceMean (g i j)) (Finset.mem_univ i),
        hdiag, add_zero, Finset.sum_congr rfl (fun j hj => hc i j (Finset.mem_erase.mp hj).1.symm),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, hcardN, Nat.cast_sub (by exact_mod_cast hn.le)]
      rw [Nat.cast_one]
    simp [hrow, Finset.sum_const, nsmul_eq_mul, hcardN, N, mul_assoc]
  have hQ : (∑ i : X, ∑ j : X, g i j) = fun _ => Q := by
    funext p
    simp only [Finset.sum_apply, g, Q]
    refine Fintype.sum_equiv p _ _ (fun i => ?_)
    calc
      _ = ∑ y : α, (v (p i) - v y)^2 := Fintype.sum_equiv p _ _ (fun _ => rfl)
      _ = _ := by
        rw [← Finset.sum_erase_add Finset.univ (fun y => (v (p i) - v y)^2) (Finset.mem_univ (p i))]
        simp
  have hmass : (referenceMean (K := K) (I := I) (O := O) (α := α)) 1 = 1 := by
    change (∑ _ : PoolDriftOrders K I O α, (1 : ℝ) * 1) / (Fintype.card (PoolDriftOrders K I O α) : ℝ) = 1
    simp
  have heval : (∑ i : X, ∑ j : X, referenceMean (g i j)) = Q := by
    simp only [← map_sum]
    rw [hQ]
    have hconst : (fun _ : PoolDriftOrders K I O α => Q) = Q • (1 : PoolDriftOrders K I O α → ℝ) := by ext p; simp
    rw [hconst, map_smul, hmass, smul_eq_mul, mul_one]
  have hdiv := ordered_pair_gap_mean d v hn hd hv
  change Q / (N * (N-1)) = 2/d at hdiv
  rw [hsum] at heval
  have hN : 1 < N := hn
  have hden : N * (N-1) ≠ 0 := mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  have hm : m = Q / (N * (N-1)) := (eq_div_iff hden).2 (by simpa [mul_comm] using heval)
  exact hm.trans hdiv

private theorem left_slot_moment [Nonempty (PoolDriftOrders K I O α)]
    (d : ℝ) (v : α → ℝ) (hn : 1 < (Fintype.card α : ℝ))
    (hd : d * ∑ i, (v i)^2 = (Fintype.card α : ℝ) - 1) (hv : ∑ i, v i = 0)
    (j : Fin K) :
    referenceMean (fun p : PoolDriftOrders K I O α => positionScore v (Sum.inl j) p * poolSlot v j.val p) = 1/d := by
  let w (p : PoolDriftOrders K I O α) := positionScore v (Sum.inl j) p * poolSlot v j.val p
  have h := reference_mean_pos_reindex (pairSwap j) w
  have hfun : w + (fun p => w ((pairSwap j).trans p)) =
      fun p => (v (p (Sum.inl (Sum.inl j))) - v (p (Sum.inr (Sum.inl j))))^2 := by
    funext p
    simp [w, positionScore, poolSlot, j.isLt, pairSwap]
    ring
  have hsum := congrArg (referenceMean (K := K) (I := I) (O := O) (α := α)) hfun
  rw [map_add, ← h, mean_gap_square d v hn hd hv _ _ Sum.inl_ne_inr] at hsum
  change referenceMean w = _
  linarith [show 2/d = 2*(1/d) by ring]

/-- Exact average of the pool score with a fixed number of marked pairs. -/
theorem tilted_pool_score_fixed [Nonempty (PoolPositions K I O ≃ α)]
    (d c : ℝ) (v : α → ℝ) (hn : 1 < (Fintype.card α : ℝ))
    (hd : d * ∑ i, (v i)^2 = (Fintype.card α : ℝ) - 1) (hv : ∑ i, v i = 0)
    (s : Finset ℕ) (hs : s ⊆ Finset.range K) :
    poolExpect (K := K) (I := I) (O := O) (fun u => ∑ a ∈ u, v a)
      (∏ j ∈ s, (1 + c • poolSlot v j)) = (s.card : ℝ) * (c/d) := by
  let w (i : Fin K ⊕ I) (p : PoolDriftOrders K I O α) :=
    positionScore v i p * ∏ j ∈ s, (1 + c * poolSlot v j p)
  have hE : poolExpect (K := K) (I := I) (O := O) (fun u => ∑ a ∈ u, v a)
      (∏ j ∈ s, (1 + c • poolSlot v j)) = referenceMean (∑ i, w i) := by
    change (∑ p : PoolDriftOrders K I O α, (∑ a ∈ referencePool p, v a) * ((∏ j ∈ s, (1 + c • poolSlot v j)) p)) / _ =
      (∑ p : PoolDriftOrders K I O α, (1 : ℝ) * (∑ i, w i) p) / _
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    simp only [one_mul, referencePool, Finset.sum_apply, Finset.prod_apply, Pi.add_apply,
      Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_image (fun x _ y _ h => Sum.inl.inj (p.injective h)), Finset.sum_mul]
    rfl
  have hw (i : Fin K ⊕ I) : referenceMean (w i) =
      match i with
      | Sum.inl j => if j.val ∈ s then c/d else 0
      | Sum.inr _ => 0 := by
    dsimp only [w]
    rw [position_tilt c s hs i]
    cases i with
    | inr i => simpa [positionScore] using mean_label_zero v hv (Sum.inl (Sum.inr i))
    | inl j =>
      by_cases hj : j.val ∈ s
      · simp only [hj, ite_true]
        have hfun : (fun p : PoolDriftOrders K I O α =>
            positionScore v (Sum.inl j) p * (1 + c * poolSlot v j.val p)) =
            positionScore v (Sum.inl j) +
            c • (fun p => positionScore v (Sum.inl j) p * poolSlot v j.val p) := by
          funext p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hfun, map_add, map_smul, left_slot_moment d v hn hd hv j]
        have hzero : referenceMean (I := I) (O := O) (positionScore v (Sum.inl j)) = 0 :=
          mean_label_zero v hv (Sum.inl (Sum.inl j))
        rw [hzero, zero_add, smul_eq_mul, mul_one_div]
      · simp only [hj, ite_false, mul_one]
        exact mean_label_zero v hv (Sum.inl (Sum.inl j))
  rw [hE, map_sum]
  simp only [hw, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (slotSet K s).card = s.card := by rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩), slotSet_map hs]
  exact congrArg (fun n : ℕ => (n : ℝ) * (c/d)) hc

/-- §12.1(a) for the truncated Poisson pool of ordered distinct labels. -/
theorem tilted_pool_score_drift [Nonempty (PoolPositions K I O ≃ α)]
    (d l t : ℝ) (v : α → ℝ) (hn : 1 < (Fintype.card α : ℝ))
    (hd : d * ∑ i, (v i)^2 = (Fintype.card α : ℝ) - 1) (hv : ∑ i, v i = 0)
    (hl : 0 < l) (hK : ⌊l+l⌋₊ ≤ K) :
    |tiltedPoolExpect (K := K) (I := I) (O := O) v l (-t*d) (fun u => ∑ a ∈ u, v a)
        + t| ≤ (3/2) * |t| * Real.exp (-l/6) := by
  let E := poolExpect (K := K) (I := I) (O := O) (fun u => ∑ a ∈ u, v a)
  have hzero : E 1 = 0 := by
    simpa [E] using tilted_pool_score_fixed d 0 v hn hd hv ∅ (Finset.empty_subset _)
  have hd0 : d ≠ 0 := by intro h; rw [h, zero_mul] at hd; linarith
  have hc : (-t*d/l)/d = -t/l := by field_simp
  let C := ⌊l+l⌋₊ + 1
  have hsum :
      (∑' n : ℕ, if (n : ℝ) ≤ 2*l then (n : ℝ) * poissonMass l n else 0) =
        ∑ n ∈ Finset.range C, (n : ℝ) * poissonMass l n := by
    have hcut (n : ℕ) : (n : ℝ) ≤ 2*l ↔ n ∈ Finset.range C := by
      rw [← Nat.le_floor_iff (by positivity : 0 ≤ 2*l), Finset.mem_range, Nat.lt_succ_iff]
      simp [two_mul]
    rw [tsum_eq_sum (s := Finset.range C)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [(hcut n).2 hn]
    · intro n hn
      simp [hcut, hn]
  change |E 1 + (∑ n ∈ Finset.range C, poissonMass l n *
      (E (∏ j ∈ Finset.range n, (1 + (-t*d/l) • poolSlot v j)) - E 1)) + t| ≤ _
  simp only [hzero, zero_add, sub_zero]
  have hterm (n : ℕ) (h : n ∈ Finset.range C) :
      poissonMass l n * E (∏ j ∈ Finset.range n, (1 + (-t*d/l) • poolSlot v j)) =
        (-t/l) * ((n : ℝ) * poissonMass l n) := by
    have hb : n ≤ K := (Nat.le_of_lt_succ (Finset.mem_range.mp h)).trans hK
    change poissonMass l n * poolExpect _ _ = _
    rw [tilted_pool_score_fixed d _ v hn hd hv _ (Finset.range_subset_range.mpr hb),
      Finset.card_range, hc]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hsum]
  exact poisson_pool_drift l t hl

end

end WindowMerge
