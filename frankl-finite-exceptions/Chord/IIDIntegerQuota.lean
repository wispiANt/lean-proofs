module

public import Chord.StarEnvelope
public import Chord.FiniteReduction

@[expose] public section

/-! The finite challenge at all nonnegative integer cutoffs, with the
same equality implication as the unrestricted statement. -/

open MeasureTheory ProbabilityTheory Set

namespace Chord

private theorem candidate_above_shiftedRank {d j k : ℕ} {m c l δ : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hm : m < 1) (hj : j ≤ k) (hk : k < d)
    (hdef : c*((k : ℝ)+l) = (d : ℝ)*m) (hδ : δ = (d : ℝ)*m-k) :
    binCDF d j (((j : ℝ)+δ)/(d : ℝ)) ≤ V d c l := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hgap := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (Nat.cast_le.mpr hj : (j : ℝ) ≤ k))
  have he : c*((j : ℝ)+l) ≤ (j : ℝ)+δ := by
    rw [hδ]
    rw [mul_sub,one_mul] at hgap
    linarith only [hdef,hgap]
  have hc₀ := zero_lt_one.trans_le hc
  have hpositive : 0 < c*((j : ℝ)+l) := by positivity
  have hfeas : c*((j : ℝ)+l) ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hm.le hd.le
    rw [hδ] at he
    have hj' : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
    linarith only [he,hh,hj']
  have hz : c*((j : ℝ)+l)/(d : ℝ) ∈ Icc 0 1 :=
    ⟨div_nonneg hpositive.le hd.le,(div_le_one hd).mpr hfeas⟩
  have hy : ((j : ℝ)+δ)/(d : ℝ) ∈ Icc 0 1 := by
    refine ⟨div_nonneg (hpositive.le.trans he) hd.le,(div_le_one hd).mpr ?_⟩
    have hh := mul_le_mul_of_nonneg_left hm.le hd.le
    rw [hδ]
    have hj' : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
    linarith only [hh,hj']
  have ha := (binCDF_strictAntiOn (hj.trans_lt hk)).antitoneOn hz hy
    ((div_le_div_iff_of_pos_right hd).mpr he)
  exact ha.trans (le_csSup (feasible_bounded hc hl) (mem_insert_of_mem _ ⟨j,hfeas,rfl⟩))

set_option maxHeartbeats 320000 in
theorem iid_bound_integer_quota {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l) (Y : Fin d → Ω → ℝ)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    {k : ℕ} (hquota : (d : ℝ)*μ/c-l = k) :
    let b := (d : ℝ)*μ/c-l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ j : ℕ, b = j ∧ c*(j+l) ≤ d ∧ candidate d c l j = V d c l) := by
  apply iid_bound_of_remaining_interior P hd hc hl Y hmeas hind hlaw hrange hmean
  intro b hd₃ hb₀ hb₁ _ hn
  let j : Fin d := ⟨0,by omega⟩
  let ρ := P.map (Y j)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hmeas j).aemeasurable).mpr inferInstance
  have hρ : ∀ᵐ z ∂ρ, z ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff (hmeas j).aemeasurable measurableSet_Icc).mpr (hrange j)
  have hM : (∫ z, z ∂ρ) = μ := by
    change (∫ z, id z ∂P.map (Y j)) = μ
    rw [integral_map (hmeas j).aemeasurable aestronglyMeasurable_id]
    exact hmean j
  have hN : ¬ ∀ᵐ z ∂ρ, z ∈ ({0,1} : Set ℝ) := by
    intro he
    apply hn
    intro i
    exact (ae_map_iff (hmeas i).aemeasurable ((measurableSet_singleton 1).insert 0)).mp
      (show ∀ᵐ z ∂P.map (Y i), z ∈ ({0,1} : Set ℝ) by rwa [hlaw i j])
  have hU := (show UnitLaw μ from ⟨ρ,inferInstance,hρ,hM⟩).mean_mem
  have hμ₁ : μ < 1 := by
    apply hU.2.lt_of_ne
    intro he
    have h := variance_deficit ρ id measurable_id hρ hM
    have h₀ : μ*(1-μ) = 0 := by rw [he,sub_self,mul_zero]
    have hV : 0 ≤ ∫ z, (id z-μ)^2 ∂ρ := integral_nonneg (fun _ => sq_nonneg _)
    exact hN (h.2.mp (le_antisymm h.1 (h₀ ▸ hV)))
  have hb : b = (k : ℝ) := hquota
  have hdef : c*((k : ℝ)+l) = (d : ℝ)*μ := by
    have h : (d : ℝ)*μ/c = (k : ℝ)+l := by linarith only [hquota]
    simpa only [mul_comm c] using ((div_eq_iff (zero_lt_one.trans_le hc).ne').mp h).symm
  let δ := (d : ℝ)*μ-k
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hδ₀ : 0 < δ := by
    dsimp [δ]
    have h₁ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)
    have h₂ := mul_pos (zero_lt_one.trans_le hc) hl
    linarith only [hdef,h₁,h₂]
  have hμ₀ : 0 < μ := by
    have hh : 0 < (d : ℝ)*μ := by dsimp [δ] at hδ₀; linarith only [hδ₀,Nat.cast_nonneg (α := ℝ) k]
    exact pos_of_mul_pos_right hh hd₀.le
  have hsm : Measurable (fun ω : Ω => ∑ i, Y i ω) := Finset.measurable_sum _ (fun i _ => hmeas i)
  have hVec : Measurable (fun ω : Ω => (Y · ω)) := measurable_pi_iff.mpr hmeas
  have hmap : P.map (fun ω : Ω => ∑ i, Y i ω) = iidSumLaw d ρ := by
    change P.map ((fun ω : Fin d → ℝ => ∑ i, ω i) ∘ (fun ω : Ω => (Y · ω))) =
      iidSumLaw d ρ
    rw [iidSumLaw, ← Measure.map_map (measurable_iidSum d) hVec,
      hind.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)]
    rw [show (fun i : Fin d => P.map (Y i)) = (fun _ : Fin d => ρ) from
      funext (fun i => hlaw i j)]
  have hp : P.real {ω | ∑ i, Y i ω ≤ b} = iidLowerTail d ρ k := by
    change _ = (iidSumLaw d ρ).real (Iic (k : ℝ))
    rw [← hmap, map_measureReal_apply hsm measurableSet_Iic,← hb]
    rfl
  rw [hp]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.cast_pos.mp hd₀))
  have hkn : k < n := by
    rw [hb] at hb₁
    have h : (k : ℝ) < (n : ℝ) := by simpa only [Nat.cast_succ,add_sub_cancel_right] using hb₁
    exact Nat.cast_lt.mp h
  by_cases hδ₁ : 1 ≤ δ
  · have h := iidIntegerDeficitGeOne hkn.le ρ hρ hM hμ₀ hμ₁ hδ₁
    have hstrict := h.1.lt_of_ne (fun he => hN (h.2 he))
    have hB := candidate_above_shiftedRank hc hl hμ₁ (j := k) le_rfl (by omega) hdef (δ := δ) rfl
    rw [show ((k : ℝ)+δ)/(n+1 : ℕ) = μ by
      dsimp only [δ]; rw [add_sub_cancel,mul_div_cancel_left₀ _ hd₀.ne']] at hB
    exact hstrict.trans_le hB
  · have h := iidIntegerDeficitLtOne_star hkn ρ hρ hM hμ₀ hμ₁ hδ₀ (lt_of_not_ge hδ₁)
    have hstrict := h.1.lt_of_ne (fun he => hN (h.2 he))
    obtain ⟨r,hr,hR⟩ := exists_quotaStar_rank (n+1) k δ
    exact hstrict.trans_le (hR.trans_le (candidate_above_shiftedRank hc hl hμ₁ hr (by omega) hdef rfl))

end Chord
