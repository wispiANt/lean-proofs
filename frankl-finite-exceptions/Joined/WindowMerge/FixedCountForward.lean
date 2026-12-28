module

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.CenterPairVariance
public import Joined.WindowMerge.ForwardBernoulli
public import Joined.WindowMerge.ForwardEnergy
public import Joined.WindowMerge.OrientationVariance

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Fintype α] [DecidableEq α] [Nonempty (PoolPositions K I O ≃ α)]

omit [Nonempty (PoolPositions K I O ≃ α)] in
private theorem mean_mono (a b : (PoolPositions K I O ≃ α) → ℝ)
    (h : ∀ p, a p ≤ b p) : referenceMean a ≤ referenceMean b := by
  change (∑ p, (1 : ℝ)*a p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ) ≤
    (∑ p, (1 : ℝ)*b p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ)
  simp only [one_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

private theorem bernoulli_error_upper {ι : Type*} [Fintype ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (g : ι → ℝ) (u m : ℝ)
    (hp : ∀ i, (p i : ℝ) ≤ u) :
    (∫ b : ι → Bool, ((∑ i, if b i = true then g i else 0)-m)^2
      ∂(Measure.pi (fun i => bernoulliMeasure true false (p i)))) ≤
    u*(∑ i, (g i)^2)+((∑ i, (p i : ℝ)*g i)-m)^2 := by
  rw [forward_bernoulli_mean_square]
  have h := forward_bernoulli_variance_upper p g u hp
  rw [forward_bernoulli_variance] at h
  exact add_le_add_left h _

/-- The second moment of the actual forward Bernoulli exchanges around
their unconditional drift, with the marked count held fixed. -/
theorem fixed_count_forward_mean_square (S : Finset (Fin K))
    (v g : α → ℝ) (c τ : ℝ) (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hclip : 2*c*τ ≤ 1)
    (hv : ∀ x, |v x| ≤ τ) (hg : ∑ i, g i = 0) (hN : 4 ≤ Fintype.card α) :
    let N := (Fintype.card α : ℝ)
    let μ := 2*(∑ i, v i*g i)/(N-1)
    forwardPoolEnergy (I := I) (O := O) S v g c (c*S.card*μ/2) ≤
      (4*c*τ+6*c^2*τ^2)*S.card*((∑ i, (g i)^2)/(N-1)) := by
  classical
  intro N μ
  let P (p : PoolPositions K I O ≃ α) (j : S) :=
    Set.projIcc 0 1 zero_le_one (c*max (poolSlot v j.val.val p) 0)
  let Q := (∑ i, (g i)^2)/(N-1)
  let G (p : PoolPositions K I O ≃ α) (j : Fin K) := poolSlot g j.val p
  let V (p : PoolPositions K I O ≃ α) (j : Fin K) := max (poolSlot v j.val p) 0
  let T (p : PoolPositions K I O ≃ α) := 2*(∑ j ∈ S, V p j * G p j)-S.card*μ
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hn1 : 1 < N := by linarith
  have hgap (p : PoolPositions K I O ≃ α) (j : Fin K) : c*V p j ≤ 2*c*τ := by
    have h : poolSlot v j.val p ≤ 2*τ := by
      rw [poolSlot, dite_eq_left j.isLt]
      linarith [(abs_le.mp (hv (p (Sum.inl (Sum.inl j))))).2,
        (abs_le.mp (hv (p (Sum.inr (Sum.inl j))))).1]
    calc
      _ ≤ c*(2*τ) := mul_le_mul_of_nonneg_left (max_le h (by positivity)) hc
      _ = _ := by ring
  have hprob (p : PoolPositions K I O ≃ α) (j : S) : (P p j : ℝ) = c*V p j := by
    have hm : c*V p j ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hc (le_max_right _ _), (hgap p j).trans hclip⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hm)
  have hsum_subtype (W : Fin K → ℝ) : (∑ j : S, W j.val) = ∑ j ∈ S, W j :=
    Finset.sum_coe_sort S W
  let L (p : PoolPositions K I O ≃ α) : ℝ :=
    ∫ b : S → Bool, ((∑ j : S, if b j = true then G p j else 0)-c*S.card*μ/2)^2
      ∂(Measure.pi (fun j => bernoulliMeasure true false (P p j)))
  let R (p : PoolPositions K I O ≃ α) : ℝ :=
    2*c*τ*(∑ j ∈ S, (G p j)^2) + (c/2)^2*(T p)^2
  have hlocal (p : PoolPositions K I O ≃ α) : L p ≤ R p := by
    have hvar : L p ≤ 2*c*τ*(∑ j : S, (G p j)^2) +
        ((∑ j : S, (P p j : ℝ)*G p j)-c*S.card*μ/2)^2 :=
      bernoulli_error_upper (P p) (fun j : S => G p j) (2*c*τ) (c*S.card*μ/2)
        (fun j => (hprob p j).trans_le (hgap p j))
    have hmean : (∑ j : S, (P p j : ℝ)*G p j) = c*(∑ j ∈ S, V p j*G p j) := by
      simp only [hprob, mul_assoc, ← Finset.mul_sum]
      exact congrArg (c * ·) (hsum_subtype (fun j => V p j * G p j))
    have he : (c*(∑ j ∈ S, V p j*G p j)-c*S.card*μ/2)^2 = (c/2)^2*(T p)^2 := by
      unfold T
      ring
    rw [hmean, he, hsum_subtype (fun j => (G p j)^2)] at hvar
    exact hvar
  have hsum : referenceMean (fun p : PoolPositions K I O ≃ α =>
      ∑ j ∈ S, (G p j)^2) = S.card*(2*Q) := by
    have h (j : Fin K) : referenceMean (fun p : PoolPositions K I O ≃ α => (G p j)^2) = 2*Q := by
      have he := reference_gap_product (I := I) (O := O) g g hg
        (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j)) Sum.inl_ne_inr hn1
      unfold G Q
      simpa only [poolSlot, j.isLt, dite_true, pow_two, mul_div_assoc] using he
    have he : (fun p : PoolPositions K I O ≃ α => ∑ j ∈ S,(G p j)^2) =
        ∑ j ∈ S, fun p => (G p j)^2 := by
      funext p
      simp only [Finset.sum_apply]
    simp only [he, map_sum, h, Finset.sum_const, nsmul_eq_mul]
  have hT : referenceMean (fun p : PoolPositions K I O ≃ α => (T p)^2) ≤
      24*S.card*τ^2*Q := reference_forward_mean_fluctuation S v g τ hτ hv hg hN
  have hLR : referenceMean L ≤ referenceMean R := mean_mono L R hlocal
  change referenceMean L ≤ _
  refine hLR.trans ?_
  have hR :
      R = (2*c*τ) • (fun p : PoolPositions K I O ≃ α => ∑ j ∈ S, (G p j)^2) +
        ((c/2)^2) • (fun p : PoolPositions K I O ≃ α => (T p)^2) := by
    funext p
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hR, map_add, map_smul, map_smul, hsum, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ (2*c*τ)*(S.card*(2*Q))+(c/2)^2*(24*S.card*τ^2*Q) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) _
    _ = _ := by ring

end
end WindowMerge
