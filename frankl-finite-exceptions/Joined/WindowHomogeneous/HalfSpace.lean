module

public import Joined.Normal
public import Joined.WindowHomogeneous.LeafProjection

@[expose] public section

/-! `|EH-1/2| ≤ Cτ` and `ξ → 0`, §11. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

theorem normalCDF_zero : normalCDF 0 = 1/2 := by
  have h := LastTools.Phi_eq_gaussian 0
  have h₁ := LastTools.Phi_zero
  exact h.symm.trans h₁

theorem continuous_normalCDF : Continuous normalCDF := by
  have h : normalCDF = LastTools.Phi := by
    funext x; exact (LastTools.Phi_eq_gaussian x).symm
  rw [h]; exact LastTools.continuous_Phi

theorem avg_indicator {Ω : Type*} (S : Finset Ω) (E : Ω → Prop) [DecidablePred E] :
    expectation S (fun x => if E x then (1:ℝ) else 0) = density S E := by
  unfold expectation density
  rw [sum_boole]

theorem density_mono {Ω : Type*} {S : Finset Ω} {E F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ x, E x → F x) : density S E ≤ density S F := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ fun x _ hx => h x hx)

/-- `|EH-1/2| ≤ Cτ` with an absolute constant. -/
theorem threshold_mean : ∃ C : ℝ, 0 < C ∧ ∀ (s : HomogeneousSequence) (i : ℕ), Good s i →
    |s.average i (s.threshold i)-1/2| ≤ C*s.tau i := by
  obtain ⟨C,hC,hN⟩ := WindowCompare.permutation_bound
  refine ⟨C,hC,fun s i h => ?_⟩
  have hNe : (1:ℕ) ≤ s.N i := by have := N_two_le h; omega
  have hd2 : 2*s.d i ≤ s.N i := Nat.mul_le_mul_right _ h.two_le
  have hnorm : (s.d i:ℝ)*(∑ x, (s.coeff i x)^2)/((s.N i:ℝ)-1) = 1 := by
    have := h.scores.2.2
    rwa [Nat.cast_sub hNe,Nat.cast_one] at this
  have h₀ := hN (s.N i) (s.d i) hd2 (s.coeff i) h.scores.2.1 hnorm
  set σ := Real.sqrt (1-(s.d i:ℝ)/(s.N i:ℕ)) with hσ
  let S := slice (s.N i) (s.d i)
  let P (x : ℝ) := density S (fun X => score (s.coeff i) X ≤ x)
  have h₀' (x : ℝ) : |P x-normalCDF (x/σ)| ≤ C*s.tau i := h₀ x
  have hsum : s.average i (s.threshold i) = 1-density S (fun X => score (s.coeff i) X < 0) := by
    have h₁ : s.average i (s.threshold i) =
        expectation S (fun X => 1-(if score (s.coeff i) X < 0 then (1:ℝ) else 0)) := by
      apply avg_congr
      intro X _
      unfold HomogeneousSequence.threshold HomogeneousSequence.V
      by_cases hX : score (s.coeff i) X < 0
      · rw [ite_eq_left hX,ite_eq_right (not_le.mpr hX)]; ring
      · rw [ite_eq_right hX,ite_eq_left (not_lt.mp hX)]; ring
    rw [h₁,avg_sub,avg_const h.nonempty,avg_indicator]
  have hup : density S (fun X => score (s.coeff i) X < 0) ≤ 1/2+C*s.tau i := by
    have h₁ : density S (fun X => score (s.coeff i) X < 0) ≤ P 0 := by
      exact density_mono fun X hX => le_of_lt hX
    have h₂ := abs_le.mp (h₀' 0)
    rw [zero_div,normalCDF_zero] at h₂
    exact h₁.trans (by linarith [h₂.2])
  have hlo : 1/2-C*s.tau i ≤ density S (fun X => score (s.coeff i) X < 0) := by
    have hlim : Tendsto (fun x => normalCDF (x/σ)-C*s.tau i) (𝓝[<] 0) (𝓝 (1/2-C*s.tau i)) := by
      have : Continuous fun x => normalCDF (x/σ)-C*s.tau i :=
        (continuous_normalCDF.comp (continuous_id.div_const σ)).sub continuous_const
      have h₁ := this.tendsto 0
      simp only [zero_div,normalCDF_zero] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h₁ : P x ≤ density S (fun X => score (s.coeff i) X < 0) := by
      exact density_mono fun X hX => lt_of_le_of_lt hX hx
    have h₂ := abs_le.mp (h₀' x)
    have h₃ : normalCDF (x/σ)-C*s.tau i ≤ P x := by linarith [h₂.1]
    exact h₃.trans h₁
  rw [hsum,abs_le]
  constructor <;> linarith

theorem abs_mu_le {C : ℝ} {s : HomogeneousSequence} {i : ℕ}
    (hC : |s.average i (s.threshold i)-1/2| ≤ C*s.tau i) :
    |s.mu i| ≤ s.average i (fun X => |s.test i X-s.threshold i X|)+C*s.tau i := by
  have h₁ : |s.average i (s.test i)-s.average i (s.threshold i)| ≤
      s.average i (fun X => |s.test i X-s.threshold i X|) := by
    unfold HomogeneousSequence.average
    rw [← avg_sub]; exact avg_abs_le _ _
  have h₂ : s.mu i = (s.average i (s.test i)-s.average i (s.threshold i))+
      (s.average i (s.threshold i)-1/2) := by
    unfold HomogeneousSequence.mu; ring
  rw [h₂]
  exact (abs_add_le _ _).trans (add_le_add h₁ hC)

/-- §11: under the hypotheses of Theorem H, `ξ → 0`. -/
theorem xi_tendsto {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) :
    Tendsto s.xi atTop (𝓝 0) := by
  obtain ⟨C,hC,hH⟩ := threshold_mean
  let e (i : ℕ) := s.average i (fun X => |s.test i X-s.threshold i X|)
  have he : Tendsto e atTop (𝓝 0) := hs.2.2.2.2
  have hτ := hs.2.2.2.1
  have hlim : Tendsto (fun i => (1+C)*s.tau i+3*e i) atTop (𝓝 0) := by
    simpa using (hτ.const_mul (1+C)).add (he.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_good hs] with i hi using (xi_pos hi).le
  · filter_upwards [eventually_good hs] with i hi
    have h₁ : s.discrepancy i ≤ e i := avg_mono fun X _ =>
      mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
    have h₂ := projection_le hi
    have h₃ := abs_mu_le (hH s i hi)
    unfold HomogeneousSequence.xi
    change _ ≤ (1+C)*s.tau i+3*e i
    change _ ≤ e i at h₂
    change _ ≤ e i+_ at h₃
    linarith

end WindowHomogeneous
