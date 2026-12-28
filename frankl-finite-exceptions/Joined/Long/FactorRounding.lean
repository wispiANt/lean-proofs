module

public import Joined.Long.FactorPhase
public import Joined.MatchingPartRecovery

@[expose] public section

/-! The extended form of 24.4: rounding from a sum of fields with external factors on any
sequence of splits. The recovery of the coefficients from the phase follows
`pair_rounding_phase_transfer` of ranks. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- Extended 24.4. If a sum of hidden fields with bounded Lipschitz external factors recovers
the cutoff at the first stop, and is the linear statistic at offset zero, then the
coefficients are close to integers in mean square. -/
theorem factor_field_rounding {D : CutoffExperiment} {F : (i : ℕ) → FactorFields (D.a i)}
    {τ : ℕ → ℤ → ℝ}
    {C κ c₁ : ℝ} {S R e : ℕ → ℝ} (h : FactorRecovery D F τ C κ c₁ S R e) (hC : 1 ≤ C)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) :
    Tendsto (fun i => (∑ x, integerDistanceSq (D.coeff i x)) / ((D.a i).r * (S i)^2))
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨i₀,h₀⟩ := eventually_atTop.mp
    ((h.valid.boxRoom hc₁ hκ h.rates).and (h.valid.size.and (h.rates.one_le.and
      (h.valid.centered.and (h.valid.rate.and (h.energy.and h.valid.valid))))))
  let f i := i+i₀
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat i₀
  have h0 (i : ℕ) := h₀ (f i) (Nat.le_add_left ..)
  let b i := D.b (f i)
  let r i := ((D.a (f i)).r : ℝ)
  let T i := S (f i)
  have hm (i : ℕ) : (b i).m ≤ (D.a (f i)).n := (h0 i).1.m_le
  let c (i : ℕ) (x : Fin (b i).m) := D.coeff (f i) (rankPairInside (b i) (hm i) x)
  let d (i : ℕ) (y : Fin (b i).N) := D.coeff (f i) (rankPairOutside (b i) (hm i) y)
  have hK (i : ℕ) : 2 ≤ (b i).K ∧ 9 * (b i).K ≤ (b i).m := by
    have := (h0 i).1.inner; exact ⟨by change 2 ≤ (D.b (f i)).K; omega, (h0 i).2.1.2.2.1⟩
  have hg (i : ℕ) : 2 ≤ (b i).g ∧ 9 * (b i).g ≤ (b i).N := by
    have := (h0 i).1.inner; exact ⟨by change 2 ≤ (D.b (f i)).g; omega, (h0 i).2.1.2.2.2⟩
  have hM (i : ℕ) : 0 < (b i).m := by have := hK i; omega
  have hN (i : ℕ) : 0 < (b i).N := by have := hg i; omega
  have hT (i : ℕ) : 1 ≤ T i := (h0 i).2.2.1.1
  have hrate (i : ℕ) := (h0 i).2.2.2.2.1
  have hr (i : ℕ) : 0 < r i := by
    by_contra hc
    have h1 : r i = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    have h2 := (hrate i).1.1
    change (1/2:ℝ) ≤ r i * _ at h2
    rw [h1, zero_mul] at h2; norm_num at h2
  have hCent (i : ℕ) := part_center (hm i) _ (h0 i).2.2.2.1
  have hSq (i : ℕ) := part_energy (hm i) _ (h0 i).2.2.2.2.2.1
  have hRoom (u v : ℕ → ℕ) (hv : ∀ i, 0 < v i) (hu : ∀ i, 2 ≤ u i ∧ 9*u i ≤ v i)
      (hRate : ∀ i, r i*((u i : ℝ)/v i) ∈ Set.Icc (1/2 : ℝ) 2) :
      ∀ᶠ i in atTop, 2 ≤ u i ∧ (u i : ℝ)/v i ≤ 1/2 ∧ 1 ≤ T i ∧
        0 < r i ∧ (u i : ℝ)/v i ≤ 2/r i ∧ (v i : ℝ) ≤ 2*r i*u i := by
    refine Eventually.of_forall fun i => ?_
    have hV : (0 : ℝ) < v i := by exact_mod_cast hv i
    have hU : 9*(u i : ℝ) ≤ v i := by exact_mod_cast (hu i).2
    have hUpper := (le_div_iff₀ (hr i)).mpr (by
      simpa only [mul_comm (a := r i)] using (hRate i).2)
    have hLower : (1/2 : ℝ)*(v i : ℝ) ≤ r i*(u i : ℝ) :=
      (le_div_iff₀ hV).mp (by rw [mul_div_assoc]; exact (hRate i).1)
    exact ⟨(hu i).1,(div_le_iff₀ hV).mpr (by linarith only [hU,Nat.cast_nonneg (α := ℝ) (u i)]),
      hT i,hr i,hUpper,by linarith only [hLower]⟩
  have hsq : Tendsto (fun i => (R (f i))^2 / ((b i).K : ℝ)) atTop (𝓝 0) := h.rates.square.comp hf
  have hPop (B : ℝ) (hB : 0 < B) (u v : ℕ → ℕ) (hv : ∀ i, 0 < v i)
      (hu : ∀ i, B * ((b i).K : ℝ) ≤ u i) (hRate : ∀ i, r i*((u i : ℝ)/v i) ≤ 2) :
      Tendsto (fun i => r i * (T i)^2 / (v i : ℝ)) atTop (𝓝 0) := by
    have h1 := hsq.const_mul (2/B)
    rw [mul_zero] at h1
    refine squeeze_zero (fun i => by have := hr i; positivity) (fun i => ?_) h1
    have hV : (0 : ℝ) < v i := by exact_mod_cast hv i
    have hKi : (0 : ℝ) < (b i).K := by exact_mod_cast (h0 i).1.K_pos
    have h2 : (T i)^2 ≤ (R (f i))^2 :=
      pow_le_pow_left₀ (by linarith [hT i]) (h0 i).2.2.1.2 2
    have h3 : r i / v i ≤ 2 / (B * (b i).K) := by
      rw [div_le_div_iff₀ hV (by positivity)]
      have h4 := hRate i
      rw [← mul_div_assoc, div_le_iff₀ hV] at h4
      exact (mul_le_mul_of_nonneg_left (hu i) (hr i).le).trans h4
    calc _ = r i / v i * (T i)^2 := by ring
      _ ≤ 2 / (B * (b i).K) * (R (f i))^2 := mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
      _ = 2 / B * ((R (f i))^2 / (b i).K) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
  let A i := matchingMeanLinearPhase (k := (b i).K) (c i) (T i)
  let B i := matchingMeanLinearPhase (k := (b i).g) (d i) (T i)
  have hPhase : Tendsto (fun i => A i*B i) atTop (𝓝 1) := by
    refine ((h.phase hC hκ hc₁).comp hf).congr fun i => ?_
    exact pair_rounding_linear_phase_exact (D.tests (f i)) (h0 i).2.2.2.2.2.2 (hm i)
      (by have := hK i; change (b i).K ≤ (b i).m; omega)
      (by have := hg i; change (b i).g ≤ (b i).N; omega) (D.coeff (f i)) (S (f i))
  have hC' := matching_left_part_recovers_integer_coefficients (fun i => (b i).m)
    (fun i => (b i).K) c T r C 2 2 hM (fun i => by have := hK i; omega)
    hC0 (by norm_num) (by norm_num) hT (hRoom _ _ hM hK fun i => (hrate i).1)
    (Eventually.of_forall fun i => (hSq i).1) (Eventually.of_forall fun i => (hCent i).1)
    (hPop 1 one_pos _ _ hM (fun i => (one_mul _).le) fun i => (hrate i).1.2) B
    (fun i => matching_mean_linear_phase_norm_le_one (d i) (T i) (hT i)) hPhase
  have hD' := matching_left_part_recovers_integer_coefficients (fun i => (b i).N)
    (fun i => (b i).g) d T r C 2 2 hN (fun i => by have := hg i; omega)
    hC0 (by norm_num) (by norm_num) hT (hRoom _ _ hN hg fun i => (hrate i).2)
    (Eventually.of_forall fun i => (hSq i).2) (Eventually.of_forall fun i => (hCent i).2)
    (hPop c₁ hc₁ _ _ hN (fun i => (h0 i).1.gap) fun i => (hrate i).2.2) A
    (fun i => matching_mean_linear_phase_norm_le_one (c i) (T i) (hT i))
    (by simpa only [mul_comm] using hPhase)
  apply (tendsto_add_atTop_iff_nat i₀).mp
  have H := hC'.add hD'
  simp only [add_zero] at H
  refine H.congr fun i => ?_
  rw [← add_div]
  refine congrArg (fun z : ℝ => z/(r i*(T i)^2)) ?_
  have hM₀ : (univ : Row (b i).m).map (rankPairInside (b i) (hm i)) =
      initialSegment (D.a (f i)).n (b i).m := map_orderEmbOfFin_univ _ _
  have hN₀ : (univ : Row (b i).N).map (rankPairOutside (b i) (hm i)) =
      (initialSegment (D.a (f i)).n (b i).m)ᶜ := map_orderEmbOfFin_univ _ _
  change (∑ x, integerDistanceSq (D.coeff (f i) (rankPairInside (b i) (hm i) x))) +
    (∑ x, integerDistanceSq (D.coeff (f i) (rankPairOutside (b i) (hm i) x))) =
      ∑ x, integerDistanceSq (D.coeff (f i) x)
  rw [← sum_add_sum_compl (initialSegment (D.a (f i)).n (b i).m), ← hM₀, sum_map, hM₀, ← hN₀, sum_map]

end WindowLong
