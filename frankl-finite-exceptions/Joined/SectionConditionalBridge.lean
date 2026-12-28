module

public import Joined.BridgeSliceMass
public import Joined.RecursiveCoupling
public import Joined.SectionCoupling
public import Joined.SectionMiddleRate

@[expose] public section

/-! The two-sided retained-middle bridge error at the full sampling rate. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Diffuse

theorem section_conditional_bridge :
    ∃ C > 0, ∀ (n d r B j : ℕ), 8 ≤ r → 0 < n → 0 < d → j ≤ 4*B →
      32*B ≤ d → 4*B*r ≤ n →
      1/(r:ℝ) ≤ (d:ℝ)/n → (d:ℝ)/n ≤ (3/2)/(r:ℝ) →
      let M := n-2*B*r
      let a := ((d-j:ℕ):ℝ)/M
      let p := (d:ℝ)/n
      let σ := Real.sqrt (p*(1-p))
      ∃ μ : Measure (Finset (Fin M) × Vec M),
        IsUniformSlice (k := d-j) (μ.map Prod.fst) ∧
        μ.map Prod.snd = stdGaussian (Vec M) ∧
        ∀ (x : ℝ), 1 ≤ x →
          μ.real {z | ∃ y ≤ M, C*(x+1+bridgeEdgeLog M r y) < |centeredPrefix z.1 a y-σ*⟪prefixVec M y,z.2⟫|} ≤
            C*Real.exp (-x)+4096*(B:ℝ)^2/d := by
  obtain ⟨K,hK,hCouple⟩ := recursive_coupling
  let C := max K 1
  have hC₀ : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₀
  have hKC : K ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro n d r B j hr hn hd hj hBd hEnds hp₀ hp₂ M a p σ
  have hB : (0:ℝ) ≤ B := by positivity
  have hjd : j ≤ d := hj.trans (Nat.le_trans (by omega) hBd)
  have hrd : 1 ≤ d-j := by omega
  have hMr : (M:ℝ) = (n:ℝ)-2*(B:ℝ)*r := by
    have he : 2*B*r ≤ n :=
      (Nat.mul_le_mul_right r (Nat.mul_le_mul_right B (by decide : 2 ≤ 4))).trans hEnds
    unfold M
    rw [Nat.cast_sub he]
    push_cast
    ring
  have hjr : ((d-j:ℕ):ℝ) = (d:ℝ)-j := Nat.cast_sub hjd
  have hE : 2*(B:ℝ)*r ≤ (n:ℝ)/2 := by
    have he : (4:ℝ)*(B:ℝ)*(r:ℝ) ≤ n := by exact_mod_cast hEnds
    linarith
  have hRate := section_middle_rate_geometry (n:ℝ) (d:ℝ) (r:ℝ) (B:ℝ) (j:ℝ)
    (by exact_mod_cast hn) (by exact_mod_cast hd) (by exact_mod_cast hr) hB (by positivity)
    (by exact_mod_cast hj) hp₀ hp₂ hE (by exact_mod_cast hBd)
  have hRate' : 0 < (M:ℝ) ∧ 1/(2*(r:ℝ)) ≤ a ∧ a ≤ 2/(r:ℝ) ∧
      (Real.sqrt (a*(1-a))-σ)^2*(M:ℝ) ≤ 256*(B:ℝ)^2/d := by
    simpa only [a,hMr,hjr,σ,p] using hRate
  have hM : 0 < M := by exact_mod_cast hRate'.1
  have hkM : d-j ≤ M := by
    have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have ha : a ≤ 1 := hRate'.2.2.1.trans ((div_le_iff₀ hr').mpr (by rw [one_mul]; exact_mod_cast (show 2 ≤ r by omega)))
    have hb : ((d-j:ℕ):ℝ) ≤ M := (div_le_one hRate'.1).mp ha
    exact_mod_cast hb
  obtain ⟨μ,hμ₀,hμ₁,hBr⟩ := hCouple r (d-j) M hr hrd hkM hRate'.2.1 hRate'.2.2.1
  refine ⟨μ,hμ₀,hμ₁,?_⟩
  intro x hx
  letI : IsProbabilityMeasure μ := bridge_joint_probability μ hμ₁
  let σ₀ := Real.sqrt (a*(1-a))
  let A₀ : Set (Finset (Fin M) × Vec M) :=
    {z | ∃ y ≤ M, C*(x+bridgeEdgeLog M r y) < |bridgeError a z.1 z.2 y|}
  let A₁ : Set (Finset (Fin M) × Vec M) :=
    {z | ∃ y ≤ M, C < |(σ₀-σ)*⟪prefixVec M y,z.2⟫|}
  have hsub : {z : Finset (Fin M) × Vec M | ∃ y ≤ M,
      C*(x+1+bridgeEdgeLog M r y) < |centeredPrefix z.1 a y-σ*⟪prefixVec M y,z.2⟫|} ⊆ A₀ ∪ A₁ := by
    rintro z ⟨y,hy,hbad⟩
    by_contra hz
    have hz₀ : |bridgeError a z.1 z.2 y| ≤ C*(x+bridgeEdgeLog M r y) :=
      le_of_not_gt fun hw => hz (Or.inl ⟨y,hy,hw⟩)
    have hz₁ : |(σ₀-σ)*⟪prefixVec M y,z.2⟫| ≤ C :=
      le_of_not_gt fun hw => hz (Or.inr ⟨y,hy,hw⟩)
    let F : ℝ := centeredPrefix z.1 a y-σ*⟪prefixVec M y,z.2⟫
    -- At the target rate the count error is the sum of the original
    -- bridge error and the Gaussian rate-replacement error.
    have h' : |F| ≤ C*(x+1+bridgeEdgeLog M r y) := by
      have he' : F = bridgeError a z.1 z.2 y+(σ₀-σ)*⟪prefixVec M y,z.2⟫ := by
        unfold F σ₀
        rw [bridgeError_eq_inner]
        unfold centeredPrefix
        ring
      rw [he']
      have ht := (abs_add_le _ _).trans (add_le_add hz₀ hz₁)
      exact ht.trans_eq (by ring)
    -- The event defining hbad is stated at the target rate.
    exact (not_lt_of_ge h') hbad
  have hA₀ : μ.real A₀ ≤ C*Real.exp (-x) := by
    have h : A₀ ⊆ {z | ∃ y ≤ M, K*(x+bridgeEdgeLog M r y) < |bridgeError a z.1 z.2 y|} := by
      rintro z ⟨y,hy,hbad⟩
      have he : 0 ≤ bridgeEdgeLog M r y := Real.log_nonneg
        ((by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity)))
      exact ⟨y,hy,(mul_le_mul_of_nonneg_right hKC (by linarith)).trans_lt hbad⟩
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono h).trans (hBr x hx))
    rw [ENNReal.toReal_ofReal (mul_nonneg hK.le (Real.exp_nonneg _))] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hKC (Real.exp_nonneg _))
  have hA₁ : μ.real A₁ ≤ 4096*(B:ℝ)^2/d := by
    let S : Set (Vec M) := {g | ∃ y ≤ M, C < |(σ₀-σ)*⟪prefixVec M y,g⟫|}
    have hS : MeasurableSet S := by
      have hi : S = ⋃ y ∈ Set.Iic M, {g | C < |(σ₀-σ)*⟪prefixVec M y,g⟫|} := by ext g; simp [S]
      rw [hi]
      exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_lt measurable_const (by fun_prop)
    have he : μ.real A₁ = (stdGaussian (Vec M)).real S := by
      change μ.real (Prod.snd ⁻¹' S) = _
      rw [measureReal_def,← Measure.map_apply measurable_snd hS,hμ₁]
      rfl
    rw [he]
    have hb := bridge_prefix_rate_failure M hM (σ₀-σ) C hC
    have hC₂ : 1 ≤ C^2 := by nlinarith only [hC₀,sq_nonneg (C-1)]
    refine hb.trans ((div_le_self (by positivity) hC₂).trans ?_)
    have hr : (σ₀-σ)^2*(M:ℝ) ≤ 256*(B:ℝ)^2/d := hRate'.2.2.2
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hA₀ hA₁)

end Diffuse
