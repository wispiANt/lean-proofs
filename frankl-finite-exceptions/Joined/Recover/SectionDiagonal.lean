module

public import Joined.Recover.BoundedWidthDiagonal
public import Joined.Recover.EndTypeLimits
public import Joined.Recover.SectionPriceTail
public import Joined.Recover.SectionScales

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Window.Recover

/-- The fixed-band limits needed for the slow choice of end grid. -/
theorem fixed_section_limits (s : Sequence) (hs : s.Base) {lam₀ : ℝ} (hCase : CaseS s lam₀)
    (B : ℕ) :
    (∀ᶠ i in atTop, 2*(B*(s.params i).r) < (s.params i).n) ∧
    Tendsto (fun i => ((s.params i).r : ℝ)*sectionS B/
      (((s.params i).n-B*(s.params i).r)-B*(s.params i).r : ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun i => (B : ℝ)^2/(s.params i).d+B*(s.params i).θ) atTop (𝓝 0) := by
  let a := s.params
  have hG := bounded_width_rate_geometry s hs
  have hrN : Tendsto (fun i => ((a i).r : ℝ)/(a i).n) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hG i).2.1) (fun i => (hG i).2.2.1)
      (by simpa using hs.2.2.const_mul (100 : ℝ))
  have hRatio : Tendsto (fun i => (2*(B : ℝ))*((a i).r/(a i).n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrN.const_mul (2*(B : ℝ))
  have hFit : ∀ᶠ i in atTop, 2*(B*(a i).r) < (a i).n := by
    filter_upwards [hRatio.eventually_lt_const zero_lt_one] with i hi
    have hn := (hG i).1
    have hi' : (2*(B : ℝ)*(a i).r)/(a i).n < 1 := by simpa only [mul_div_assoc] using hi
    have h := (div_lt_iff₀ hn).mp hi'
    rw [one_mul,mul_assoc] at h
    exact_mod_cast h
  refine ⟨hFit,?_ ,?_⟩
  · have hN : Tendsto (fun i => ((a i).r : ℝ)/(a i).n*sectionS B) atTop (𝓝 0) := by
      simpa only [zero_mul] using hrN.mul_const ((sectionS B : ℕ) : ℝ)
    have hD : Tendsto (fun i => 1-2*(B : ℝ)*((a i).r/(a i).n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hRatio
    refine (show Tendsto (fun i => (((a i).r : ℝ)/(a i).n*sectionS B)/
        (1-2*(B : ℝ)*((a i).r/(a i).n : ℝ))) atTop (𝓝 0) by
        have h := hN.div hD one_ne_zero
        change Tendsto (fun i => (((a i).r : ℝ)/(a i).n*sectionS B)/
          (1-2*(B : ℝ)*((a i).r/(a i).n : ℝ))) atTop (𝓝 (0/(1 : ℝ))) at h
        rwa [zero_div] at h).congr' ?_
    filter_upwards [hFit] with i hi
    have hn := (hG i).1
    have h₁ : B*(a i).r ≤ (a i).n := by omega
    have h₂ : B*(a i).r ≤ (a i).n-B*(a i).r := by omega
    change (((a i).r : ℝ)/(a i).n*sectionS B)/(1-2*(B : ℝ)*((a i).r/(a i).n : ℝ)) =
      ((a i).r : ℝ)*sectionS B/(((a i).n-B*(a i).r)-B*(a i).r : ℕ)
    rw [Nat.cast_sub h₂,Nat.cast_sub h₁,Nat.cast_mul]
    have h₃ : (0 : ℝ) < (a i).n-(B : ℝ)*(a i).r-(B : ℝ)*(a i).r := by
      have h : (2*(B : ℝ))*(a i).r < (a i).n := by exact_mod_cast (show 2*B*(a i).r < (a i).n by
        rwa [mul_assoc])
      linarith only [h]
    have hDen : 1-2*(B : ℝ)*((a i).r/(a i).n : ℝ) =
        ((a i).n-(B : ℝ)*(a i).r-(B : ℝ)*(a i).r)/(a i).n := by
      have hn' : ((a i).n : ℝ) ≠ 0 := hn.ne'
      rw [sub_div,sub_div,div_self hn']
      ring
    rw [hDen,div_div_eq_mul_div]
    congr 1
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (show ((a i).n : ℝ) ≠ 0 from hn.ne')]
  · obtain ⟨_,hD,_,_,_,_⟩ := bounded_width_rates s hs hCase 0
    simpa only [zero_add,mul_zero] using
      ((tendsto_const_nhds (x := (B : ℝ)^2)).div_atTop hD).add (hs.2.2.const_mul (B : ℝ))

/-- Simultaneously choose the middle boundary scale, the price threshold,
and the Poisson approximation error of §7. -/
theorem bounded_section_diagonal (s : Sequence) (hs : s.Base) {lam₀ C : ℝ}
    (hCase : CaseS s lam₀) (hC : 0 < C) (R : ℕ → ℕ) :
    ∃ σ : SectionSpec s, σ.C₀ = C ∧ (∀ i, 2 ≤ σ.B i) ∧ Tendsto σ.B atTop atTop ∧
      σ.scale ∧ σ.poissonClose ∧
      (∀ i, σ.H₀ i+1 = sectionH C (σ.B i)) ∧
      ∀ᶠ i in atTop, R (σ.B i) ≤ (s.params i).r ∧
        (s.params i).r/(σ.B i : ℝ)+1 < (s.params i).r*(2/(σ.B i : ℝ)) ∧
        2*(σ.B i*(s.params i).r) < (s.params i).n := by
  let a := s.params
  let P (B i : ℕ) := 2 ≤ B → R B ≤ (a i).r ∧
    (a i).r/(B : ℝ)+1 < (a i).r*(2/(B : ℝ)) ∧ 2*(B*(a i).r) < (a i).n
  let err₁ (B i : ℕ) := ((a i).r : ℝ)*sectionS B/(((a i).n-B*(a i).r)-B*(a i).r : ℕ)
  let err₂ (B i : ℕ) := (B : ℝ)^2/(a i).d+B*(a i).θ
  let err₃ (B i : ℕ) := if 0 < B then
    ∑ τ, |(endTypeLaw (a i) B).real {τ}-(endPoissonLaw (a i).r B).real {τ}| else 0
  have hP (B : ℕ) : ∀ᶠ i in atTop, P B i := by
    filter_upwards [hs.2.1.eventually (eventually_ge_atTop (R B)),
      hs.2.1.eventually (eventually_ge_atTop (B+1)),(fixed_section_limits s hs hCase B).1]
      with i hi hr hFit hB
    have hB₀ : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hr' : (B : ℝ)+1 ≤ (a i).r := by exact_mod_cast hr
    have hi' : (1 : ℝ) < (a i).r/B := (lt_div_iff₀ hB₀).mpr (by linarith only [hr'])
    refine ⟨hi,?_,hFit⟩
    change ((a i).r : ℝ)/B+1 < (a i).r*(2/(B : ℝ))
    rw [show ((a i).r : ℝ)*(2/(B : ℝ))=2*((a i).r/(B : ℝ)) by ring]
    linarith only [hi']
  have hErr (B : ℕ) : Tendsto (fun i => err₁ B i+err₂ B i+err₃ B i) atTop (𝓝 0) := by
    obtain ⟨_,h₁,h₂⟩ := fixed_section_limits s hs hCase B
    have h₃ : Tendsto (err₃ B) atTop (𝓝 0) := by
      by_cases hB : 0 < B
      · simpa only [err₃,ite_eq_left hB] using fixed_endType_poisson_close s hs hCase hB
      · simpa only [err₃,ite_eq_right hB] using (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [zero_add] using (h₁.add h₂).add h₃
  obtain ⟨B,hB,hBT,hP,hE⟩ := exists_slow_price_diagonal P
    (fun b i => err₁ b i+err₂ b i+err₃ b i) hP hErr
  let σ : SectionSpec s := ⟨B,sectionS ∘ B,fun i => (B i : ℝ)*(a i).r,C,hC⟩
  have hNon (i : ℕ) : 0 ≤ err₁ (B i) i ∧ 0 ≤ err₂ (B i) i ∧ 0 ≤ err₃ (B i) i := by
    have hG := bounded_width_rate_geometry s hs i
    have hθ : 0 ≤ (a i).θ := nonneg_of_mul_nonneg_right (hG.2.1.trans hG.2.2.1) (by norm_num)
    refine ⟨by dsimp [err₁]; positivity,by dsimp [err₂]; positivity,?_⟩
    unfold err₃
    split <;> positivity
  have h₁ : Tendsto (fun i => err₁ (B i) i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hNon i).1) (fun i => by
      obtain ⟨_,h₂,h₃⟩ := hNon i
      linarith only [h₂,h₃]) hE
  have h₂ : Tendsto (fun i => err₂ (B i) i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hNon i).2.1) (fun i => by
      obtain ⟨h₁,_,h₃⟩ := hNon i
      linarith only [h₁,h₃]) hE
  have h₃ : Tendsto (fun i => err₃ (B i) i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hNon i).2.2) (fun i => by
      obtain ⟨h₁,h₂,_⟩ := hNon i
      linarith only [h₁,h₂]) hE
  have hL (i : ℕ) : σ.L₀ i/(a i).r = B i := by
    have hr : ((a i).r : ℝ) ≠ 0 := by
      exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1).ne'
    exact mul_div_cancel_right₀ _ hr
  have hDim (i : ℕ) : (a i).n-B i*(a i).r-B i*(a i).r = σ.middle i := by
    rw [Nat.sub_sub]
    unfold σ SectionSpec.middle
    congr 1
    ring
  have hMiddle : Tendsto (fun i => ((a i).r : ℝ)*σ.S i/σ.middle i) atTop (𝓝 0) := by
    have hSi (i : ℕ) : σ.S i = sectionS (B i) := rfl
    simpa only [err₁,hDim,hSi] using h₁
  refine ⟨σ,rfl,hB,hBT,⟨sectionS_tendsto.comp hBT,?_,?_,hMiddle,h₂⟩,?_,?_,hP.mono fun i hi => hi (hB i)⟩
  · intro i
    have hi : (1 : ℝ) ≤ B i := by exact_mod_cast ((by decide : 1 ≤ 2).trans (hB i))
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hi
  · refine (tendsto_natCast_atTop_atTop.comp hBT).congr ?_
    intro i
    exact (hL i).symm
  · have hi (i : ℕ) : 0 < B i := (by decide : 0 < 2).trans_le (hB i)
    simpa only [SectionSpec.poissonClose,σ,err₃,ite_eq_left (hi _)] using h₃
  · intro i
    unfold SectionSpec.H₀ SectionSpec.x
    change C*(Real.log (2+sectionS (B i))+1+Real.log (2+σ.L₀ i/(a i).r))+
      2*Real.sqrt (sectionS (B i))+1 = sectionH C (B i)
    rw [hL]
    rfl

end Window.Recover
