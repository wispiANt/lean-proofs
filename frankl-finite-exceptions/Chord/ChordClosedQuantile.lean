module

public import Chord.ChordQuantile
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! Continuous binomial quantiles including both probability endpoints. -/

open Set
open scoped unitInterval

namespace Chord

private theorem binCDF_total_zero (d k : ℕ) : binCDF d k ((0 : ℝ)/d) = 1 := by
  rw [zero_div,binCDF_at_zero]

private theorem binCDF_total_one {d k : ℕ} (hk : k < d) :
    binCDF d k ((d : ℝ)/d) = 0 := by
  rw [div_self (Nat.cast_ne_zero.mpr (by omega)),binCDF_at_one hk]

noncomputable def unitBinCDF {d k : ℕ} (hk : k < d) (x : Icc 0 (d : ℝ)) : I :=
  ⟨binCDF d k ((x : ℝ)/d), by
    have h := (binCDF_total_strictAntiOn hk).antitoneOn
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h₀ := h x.property ⟨hd,le_rfl⟩ x.property.2
    have h₁ := h ⟨le_rfl,hd⟩ x.property x.property.1
    dsimp only at h₀ h₁
    rw [binCDF_total_one hk] at h₀
    rw [binCDF_total_zero] at h₁
    exact ⟨h₀,h₁⟩⟩

theorem unitBinCDF_bijective {d k : ℕ} (hk : k < d) : Function.Bijective (unitBinCDF hk) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply (binCDF_total_strictAntiOn hk).injOn x.property y.property
    exact congrArg Subtype.val hxy
  · intro p
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    by_cases h₀ : (p : ℝ) = 0
    · refine ⟨⟨d,hd,le_rfl⟩,Subtype.ext ?_⟩
      exact (binCDF_total_one hk).trans h₀.symm
    · by_cases h₁ : (p : ℝ) = 1
      · refine ⟨⟨0,le_rfl,hd⟩,Subtype.ext ?_⟩
        exact (binCDF_total_zero d k).trans h₁.symm
      · obtain ⟨z,hz,he⟩ := exists_binCDF_quantile hk
          ⟨p.property.1.lt_of_ne (Ne.symm h₀),p.property.2.lt_of_ne h₁⟩
        exact ⟨⟨z,Ioo_subset_Icc_self hz⟩,Subtype.ext he⟩

noncomputable def binCDFEquiv {d k : ℕ} (hk : k < d) : Icc 0 (d : ℝ) ≃ I :=
  Equiv.ofBijective (unitBinCDF hk) (unitBinCDF_bijective hk)

private theorem continuous_binCDFEquiv {d k : ℕ} (hk : k < d) : Continuous (binCDFEquiv hk) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  have h : Continuous (binCDF (n+1) k) :=
    continuous_iff_continuousAt.mpr fun x => (binCDF_hasDerivAt (show k ≤ n by omega) x).continuousAt
  exact (h.comp (continuous_subtype_val.div_const _)).subtype_mk _

noncomputable def closedBinQuantile {d k : ℕ} (hk : k < d) (p : I) : ℝ :=
  ((binCDFEquiv hk).symm p : Icc 0 (d : ℝ))

theorem continuous_closedBinQuantile {d k : ℕ} (hk : k < d) :
    Continuous (closedBinQuantile hk) :=
  continuous_subtype_val.comp (continuous_binCDFEquiv hk).homeoOfEquivCompactToT2.symm.continuous

theorem closedBinQuantile_mem {d k : ℕ} (hk : k < d) (p : I) :
    closedBinQuantile hk p ∈ Icc 0 (d : ℝ) := ((binCDFEquiv hk).symm p).property

theorem binCDF_closedBinQuantile {d k : ℕ} (hk : k < d) (p : I) :
    binCDF d k (closedBinQuantile hk p/d) = p :=
  congrArg Subtype.val ((binCDFEquiv hk).apply_symm_apply p)

theorem closedBinQuantile_strictAnti {d k : ℕ} (hk : k < d) :
    StrictAnti (closedBinQuantile hk) := by
  intro p q hpq
  by_contra! h
  have hh := (binCDF_total_strictAntiOn hk).antitoneOn
    (closedBinQuantile_mem hk p) (closedBinQuantile_mem hk q) h
  rw [binCDF_closedBinQuantile,binCDF_closedBinQuantile] at hh
  exact hpq.not_ge hh

theorem closedBinQuantile_eq {d k : ℕ} (hk : k < d) (p : I) (hp : (p : ℝ) ∈ Ioo 0 1) :
    closedBinQuantile hk p = binQuantile hk p := by
  apply (binCDF_total_strictAntiOn hk).injOn (closedBinQuantile_mem hk p)
    (Ioo_subset_Icc_self (binQuantile_spec hk hp).1)
  dsimp only
  rw [binCDF_closedBinQuantile,(binQuantile_spec hk hp).2]

end Chord
