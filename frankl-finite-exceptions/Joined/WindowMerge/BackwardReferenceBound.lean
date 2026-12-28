module

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.BackwardBernoulli
public import Joined.WindowMerge.CenterPairVariance
public import Joined.WindowMerge.PoolNormalization
public import Joined.WindowMerge.ResetSecondMoment

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Fintype α] [DecidableEq α] [Nonempty (PoolPositions K I O ≃ α)]

/-- The backward predictor in the final low/high orientation model. -/
theorem pool_mark_unit_interval : (0 : ℝ) ≤ 1 := zero_le_one

def backwardReferenceEnergy (S : Finset (Fin K)) (v : α → ℝ) (c m : ℝ) : ℝ :=
  let Δ (p : PoolPositions K I O ≃ α) (j : Fin K) := |poolSlot v j.val p|
  let P (p : PoolPositions K I O ≃ α) (j : S) :=
    Set.projIcc 0 1 pool_mark_unit_interval ((1+c*Δ p j)/(1+1))
  referenceMean (fun p : PoolPositions K I O ≃ α =>
    ∫ b : S → Bool, ((∑ j : S, if b j = true then c*(Δ p j)^2/(1+c*Δ p j) else 0)-m)^2
      ∂(Measure.pi (fun j => bernoulliMeasure true false (P p j))))

omit [Nonempty (PoolPositions K I O ≃ α)] in
private theorem mean_mono_backward (A B : (PoolPositions K I O ≃ α) → ℝ)
    (h : ∀ p, A p ≤ B p) : referenceMean A ≤ referenceMean B := by
  change (∑ p, (1 : ℝ)*A p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ) ≤
    (∑ p, (1 : ℝ)*B p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ)
  simp only [one_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

private theorem pop_gap_fourth_bound (v : α → ℝ) (d τ : ℝ)
    (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (Fintype.card α : ℝ)-1)
    (hN : 1 < (Fintype.card α : ℝ)) :
    ((∑ i, ∑ j, (v i-v j)^4) / (Fintype.card α*((Fintype.card α : ℝ)-1))) ≤
      8*τ^2/d := by
  let N := (Fintype.card α : ℝ)
  have hsquare : (∑ i, ∑ j, (v i-v j)^2)/(N*(N-1)) = 2/d := by
    have hD (i : α) : ∑ j ∈ Finset.univ.erase i, (v i-v j)^2 = ∑ j, (v i-v j)^2 := by
      rw [← Finset.sum_erase_add Finset.univ (fun j => (v i-v j)^2) (Finset.mem_univ i)]
      simp
    have h := ordered_pair_gap_mean d v hN hnorm hcenter
    simpa only [hD, N] using h
  have hn : 1 < N := hN
  have hm : (∑ i, ∑ j, (v i-v j)^4) ≤ (4*τ^2)*(∑ i, ∑ j, (v i-v j)^2) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hh := (abs_sub (v i) (v j)).trans (add_le_add (hv i) (hv j))
    have he : (v i-v j)^2 ≤ (τ+τ)^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg (add_nonneg hτ hτ)] using hh)
    have h : (v i-v j)^2 ≤ 4*τ^2 := by nlinarith only [he]
    simpa only [← pow_add, show 2+2 = 4 by decide] using
      mul_le_mul_of_nonneg_right h (sq_nonneg (v i-v j))
  refine (div_le_div_of_nonneg_right hm (mul_nonneg (by linarith) (by linarith))).trans_eq ?_
  change (4*τ^2)*(∑ i, ∑ j, (v i-v j)^2)/(N*(N-1)) = _
  rw [mul_div_assoc, hsquare]
  ring

/-- Fixed-count backward fluctuation before conditioning further on the
unlabeled selected set. -/
theorem backward_reference_energy_fixed (S : Finset (Fin K)) (v : α → ℝ)
    (d c τ : ℝ) (hd : 0 < d) (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hclip : 2*c*τ ≤ 1)
    (hv : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (Fintype.card α : ℝ)-1) (hN : 4 ≤ Fintype.card α) :
    backwardReferenceEnergy (I := I) (O := O) S v c (c*S.card/d) ≤
      8*c^2*τ^2*S.card/d := by
  let N := (Fintype.card α : ℝ)
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hn1 : 1 < N := by linarith
  let Δ (p : PoolPositions K I O ≃ α) (j : Fin K) := |poolSlot v j.val p|
  let P (p : PoolPositions K I O ≃ α) (j : S) :=
    Set.projIcc 0 1 zero_le_one ((1+c*Δ p j)/(1+1))
  let L (p : PoolPositions K I O ≃ α) :=
    ∫ b : S → Bool, ((∑ j : S, if b j = true then c*(Δ p j)^2/(1+c*Δ p j) else 0)-c*S.card/d)^2
      ∂(Measure.pi (fun j => bernoulliMeasure true false (P p j)))
  let M (p : PoolPositions K I O ≃ α) := ((∑ j ∈ S, (Δ p j)^2)-S.card*(2/d))^2
  let R (p : PoolPositions K I O ≃ α) :=
    (c^2/2)*(∑ j ∈ S, (Δ p j)^4) + (c/2)^2*M p
  have hΔ (p : PoolPositions K I O ≃ α) (j : Fin K) : Δ p j ≤ 2*τ := by
    have h := (abs_sub (v (p (Sum.inl (Sum.inl j)))) (v (p (Sum.inr (Sum.inl j))))).trans
      (add_le_add (hv _) (hv _))
    simpa only [Δ, poolSlot, j.isLt, dite_true, two_mul] using h
  have hlocal (p : PoolPositions K I O ≃ α) : L p ≤ R p := by
    have hprob (j : S) : c*Δ p j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hΔ p j) hc).trans (by linarith only [hclip])
    have h := backward_orientation_mean_square (fun j : S => Δ p j) c (c*S.card/d)
      hc (fun j => abs_nonneg _) hprob
    dsimp only at h
    have he (j : S) : P p j = ⟨(1+c*Δ p j)/2, by
        have h0 := mul_nonneg hc (abs_nonneg (poolSlot v j.val.val p))
        exact ⟨by dsimp [Δ]; linarith, by linarith [hprob j]⟩⟩ :=
      by
        unfold P
        rw [one_add_one_eq_two]
        exact Set.projIcc_of_mem zero_le_one _
    have hsum (q : Fin K → ℝ) : (∑ j : S, q j.val) = ∑ j ∈ S, q j :=
      Finset.sum_coe_sort S q
    have hL : L p ≤ (c^2/2)*(∑ j : S, (Δ p j)^4) +
        ((c/2)*(∑ j : S, (Δ p j)^2)-c*S.card/d)^2 := by
      unfold L
      simp only [he]
      exact h
    rw [hsum (fun j => (Δ p j)^4), hsum (fun j => (Δ p j)^2)] at hL
    refine hL.trans_eq ?_
    unfold R M
    ring
  have hF : (∑ i, ∑ j, (v i-v j)^2)/(N*(N-1)) = 2/d := by
    have hD (i : α) : ∑ j ∈ Finset.univ.erase i, (v i-v j)^2 = ∑ j, (v i-v j)^2 := by
      rw [← Finset.sum_erase_add Finset.univ (fun j => (v i-v j)^2) (Finset.mem_univ i)]
      simp
    have h := ordered_pair_gap_mean d v hn1 hnorm hcenter
    simpa only [hD,N] using h
  have hM : referenceMean M ≤ 16*S.card*τ^2/d := by
    have h := reference_raw_pair_sum_variance (I := I) (O := O) S
       (fun i j => (v i-v j)^2) (fun i j => by ring) (fun _ => by simp) hN
    dsimp only at h
    change referenceMean (fun p : PoolPositions K I O ≃ α => _) ≤
      2*S.card*((∑ i, ∑ j, ((v i-v j)^2)^2)/(N*(N-1))) at h
    have h' : referenceMean M ≤ 2*S.card*((∑ i, ∑ j, (v i-v j)^4)/(N*(N-1))) := by
      simpa only [M, Δ, poolSlot, Fin.isLt, dite_true, sq_abs,
        hF, N, ← pow_mul, show 2*2 = 4 by decide] using h
    exact (h'.trans (mul_le_mul_of_nonneg_left
      (pop_gap_fourth_bound v d τ hτ hv hcenter hnorm hn1) (by positivity))).trans_eq (by ring)
  have h4 (j : Fin K) : referenceMean (fun p : PoolPositions K I O ≃ α => (Δ p j)^4)
      ≤ 8*τ^2/d := by
    have hraw := reference_gap_product (I := I) (O := O) v v hcenter
      (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j)) Sum.inl_ne_inr hn1
    have hd2 : referenceMean (fun p : PoolPositions K I O ≃ α => (Δ p j)^2) = 2/d := by
      have he : 2*(∑ i, (v i)^2)/(N-1) = 2/d := by
        have h1 : N-1 ≠ 0 := by linarith
        have hnorm' : d*(∑ i, (v i)^2) = N-1 := hnorm
        apply (div_eq_div_iff h1 hd.ne').2
        calc
          _ = 2*(d*∑ i, (v i)^2) := by ring
          _ = _ := congrArg (2 * ·) hnorm'
      rw [← he]
      simp only [N, Δ, poolSlot, j.isLt, dite_true, sq_abs]
      simpa only [pow_two] using hraw
    have haux (p : PoolPositions K I O ≃ α) : (Δ p j)^4 ≤ (4*τ^2)*(Δ p j)^2 := by
      have h3 : (Δ p j)^2 ≤ (2*τ)^2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hΔ p j)
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Δ p j))
      convert h4 using 1 <;> ring
    calc
      _ ≤ referenceMean (fun p => (4*τ^2)*(Δ p j)^2) := mean_mono_backward _ _ haux
      _ = _ := by
        change referenceMean ((4*τ^2) • (fun p => (Δ p j)^2)) = _
        rw [map_smul, smul_eq_mul, hd2]
        ring
  have hsum : referenceMean (fun p : PoolPositions K I O ≃ α => ∑ j ∈ S, (Δ p j)^4)
      ≤ S.card*(8*τ^2/d) := by
    have he : (fun p : PoolPositions K I O ≃ α => ∑ j ∈ S, (Δ p j)^4) =
        ∑ j ∈ S, fun p => (Δ p j)^4 := by funext p; simp
    rw [he, map_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum fun j (_ : j ∈ S) => h4 j)
  change referenceMean L ≤ _
  refine (mean_mono_backward L R hlocal).trans ?_
  have hR : R = (c^2/2) • (fun p => ∑ j ∈ S, (Δ p j)^4) + (c/2)^2 • M := by
    funext p
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hR, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left hsum (by positivity))
    (mul_le_mul_of_nonneg_left hM (by positivity))).trans_eq (by ring)

/-- The triangle estimate for squared backward error separates a deterministic
shift in its center from the conditional exchange fluctuations. -/
theorem backward_reference_energy_recenter (S : Finset (Fin K)) (v : α → ℝ) (c m b : ℝ) :
    backwardReferenceEnergy (I := I) (O := O) S v c m ≤
      2*backwardReferenceEnergy (I := I) (O := O) S v c b + 2*(b-m)^2 := by
  let Δ (p : PoolPositions K I O ≃ α) (j : Fin K) := |poolSlot v j.val p|
  let P (p : PoolPositions K I O ≃ α) (j : S) :=
    Set.projIcc 0 1 zero_le_one ((1+c*Δ p j)/(1+1))
  let ν (p : PoolPositions K I O ≃ α) :=
    Measure.pi (fun j : S => bernoulliMeasure true false (P p j))
  let D (p : PoolPositions K I O ≃ α) (w : S → Bool) :=
    ∑ j : S, if w j = true then c*(Δ p j)^2/(1+c*Δ p j) else 0
  let E (x : ℝ) (p : PoolPositions K I O ≃ α) := ∫ w, (D p w-x)^2 ∂ν p
  have h (p : PoolPositions K I O ≃ α) :
      E m p ≤ 2*E b p + 2*(b-m)^2 := by
    have hlocal (w : S → Bool) :
        (D p w-m)^2 ≤ 2*(D p w-b)^2 + 2*(b-m)^2 := by
      nlinarith [sq_nonneg (D p w-b-(b-m))]
    calc
      _ ≤ ∫ w, 2*(D p w-b)^2 + 2*(b-m)^2 ∂ν p :=
        integral_mono Integrable.of_finite Integrable.of_finite hlocal
      _ = _ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const]
        simp [E, ν]
  have hr : referenceMean (E m) ≤ referenceMean (fun p => 2*E b p+2*(b-m)^2) := by
    change (∑ p, (1 : ℝ)*E m p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ) ≤
      (∑ p, (1 : ℝ)*(2*E b p+2*(b-m)^2))/(Fintype.card (PoolPositions K I O ≃ α) : ℝ)
    simp only [one_mul]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)
  have hfun : (fun p => 2*E b p+2*(b-m)^2) = (2 : ℝ) • E b + (fun _ => 2*(b-m)^2) := rfl
  have hconst (x : ℝ) : referenceMean (fun _ : PoolPositions K I O ≃ α => x) = x := by
    change (∑ _ : PoolPositions K I O ≃ α, (1 : ℝ)*x) /
      (Fintype.card (PoolPositions K I O ≃ α) : ℝ) = x
    simp
  rw [hfun, map_add, map_smul, smul_eq_mul, hconst] at hr
  exact hr

/-- Averaging the backward-reference predictor over the mark count gives
the quadratic error scale in §12.4(b), before conditioning on the pool. -/
theorem poisson_backward_reference_energy (v : α → ℝ) (s d l τ : ℝ)
    (hs : 0 ≤ s) (hd : 0 < d) (hl : 0 < l) (hτ : 0 ≤ τ)
    (hclip : 2*(s*d/l)*τ ≤ 1) (hK : ⌊l+l⌋₊ ≤ K)
    (hv : ∀ x, |v x| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*∑ i, (v i)^2 = (Fintype.card α : ℝ)-1) (hN : 4 ≤ Fintype.card α) :
    let c := s*d/l
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      backwardReferenceEnergy (I := I) (O := O) (slotSet K (Finset.range n.val)) v c s) ≤
      32*c^2*l*τ^2/d + 2*s^2/l := by
  intro c
  let F (n : Fin (⌊l+l⌋₊+1)) :=
    backwardReferenceEnergy (I := I) (O := O) (slotSet K (Finset.range n.val)) v c s
  let A := 32*c^2*l*τ^2/d
  let B := 2*(s/l)^2
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hs hd.le) hl.le
  have hF (n : Fin (⌊l+l⌋₊+1)) :
      F n ≤ A+B*((n.val : ℝ)-l)^2 := by
    let S := slotSet K (Finset.range n.val)
    have hncap : n.val ≤ ⌊l+l⌋₊ := Nat.le_of_lt_succ n.isLt
    have hnK : n.val ≤ K := hncap.trans hK
    have hnreal : (n.val : ℝ) ≤ 2*l := by
      rw [two_mul, ← Nat.le_floor_iff (add_nonneg hl.le hl.le)]
      exact hncap
    have hS : S.card = n.val := by
      rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩),
        show S.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n.val from
          slotSet_map (Finset.range_subset_range.mpr hnK), Finset.card_range]
    have h := backward_reference_energy_fixed (I := I) (O := O) S v d c τ
      hd hc hτ hclip hv hcenter hnorm hN
    have he : c*S.card/d-s = (s/l)*((n.val : ℝ)-l) := by
      rw [hS]
      dsimp only [c]
      field_simp [hl.ne', hd.ne']
    calc
      F n ≤ 2*backwardReferenceEnergy (I := I) (O := O) S v c (c*S.card/d) +
        2*(c*S.card/d-s)^2 := backward_reference_energy_recenter S v c _ _
      _ ≤ 2*(8*c^2*τ^2*S.card/d)+2*(c*S.card/d-s)^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num)) _
      _ ≤ 2*(8*c^2*τ^2*(2*l)/d)+2*(c*S.card/d-s)^2 := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simpa only [hS] using hnreal) (by positivity)) hd.le)
          (by norm_num)) _
      _ = _ := by rw [he]; unfold A B; ring
  change (∑ n, resetCountMass l n*F n) ≤ A+2*s^2/l
  refine (reset_count_average_quadratic l A B hl.le (by positivity) F hF).trans_eq ?_
  dsimp only [B]
  field_simp [hl.ne']

end
end WindowMerge
