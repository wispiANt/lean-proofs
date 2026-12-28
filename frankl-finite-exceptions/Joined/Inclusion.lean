module

public import Joined.Spectral

@[expose] public section

universe u v w

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {α : Type u} [decAlpha : DecidableEq α]

/-- Average a function of a smaller set over the subsets of a larger set. -/
noncomputable def inclusionMean (k : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  Last.Lev.realExpect (X.powersetCard k) f

private theorem inclusion_disjoint_complement {I X : Finset α} (h : X ⊆ I)
    (k : ℕ) (f : Finset α → ℝ) :
    inclusionMean k f X = Last.disMean I k f (I \ X) := by
  rw [Last.disMean_eq, Last.Lev.dis_apply, Finset.sdiff_sdiff_eq_self h]
  rfl

private def complementEquiv (I : Finset α) : Equiv.Perm (Finset α) := by
  let f (X : Finset α) := if X ⊆ I then I \ X else X
  have hf : Function.Involutive f := by
    intro X
    by_cases hX : X ⊆ I
    · simp [f, hX, Finset.sdiff_sdiff_eq_self hX, sdiff_subset]
    · simp [f, hX]
  exact ⟨f, f, hf, hf⟩

private theorem complementEquiv_apply {I X : Finset α} (h : X ⊆ I) :
    complementEquiv I X = I \ X := by simp [complementEquiv, h]

private theorem complement_mem_iff {I : Finset α} {l : ℕ} (hl : l ≤ I.card) (X : Finset α) :
    X ∈ I.powersetCard l ↔ complementEquiv I X ∈ I.powersetCard (I.card - l) := by
  by_cases hX : X ⊆ I
  · rw [complementEquiv_apply hX, mem_powersetCard, mem_powersetCard, card_sdiff_of_subset hX]
    have hle := card_le_card hX
    simp only [hX, sdiff_subset, true_and]
    omega
  · simp [complementEquiv, mem_powersetCard, hX]

/-- Paper 2.4(b), exact squared norm multiplier of inclusion averaging. -/
theorem inclusion_multiplier {I : Finset α} {k l i : ℕ} (hkl : k ≤ l) (hl : l ≤ I.card)
    {g : Finset α → ℝ} (hg : Last.Level I k i g) :
    Last.Lev.ms I l (inclusionMean k g) =
      ((k.descFactorial i : ℝ) * (I.card - l).descFactorial i /
        ((l.descFactorial i : ℝ) * (I.card - k).descFactorial i)) * Last.Lev.ms I k g := by
  have hmean : Last.Lev.ms I l (inclusionMean k g) =
      Last.Lev.ms I (I.card - l) (Last.disMean I k g) := by
    simp only [Last.Lev.ms_apply]
    apply Finset.expect_equiv (complementEquiv I) (complement_mem_iff hl)
    intro X hX
    have hs := (mem_powersetCard.mp hX).1
    rw [complementEquiv_apply hs, inclusion_disjoint_complement hs]
  rw [hmean, disjoint_multiplier (by omega : I.card - l + k ≤ I.card) hg]
  simp only [Last.fall, show I.card - (I.card - l) = l by omega, div_mul_div_comm]

/-- Inclusion averaging takes a function of one orthogonal degree to the same degree. -/
theorem inclusion_preserves_degree {I : Finset α} {k l i : ℕ} (hkl : k ≤ l) (hl : l ≤ I.card)
    {g : Finset α → ℝ} (hg : Last.Level I k i g) :
    Last.Lev.res I l (inclusionMean k g) ∈ Last.Lev.L I l i := by
  have h := disjoint_preserves_degree (by omega : I.card - l + k ≤ I.card) (Last.Lev.level_mem hg)
  have ht := disjoint_preserves_degree (by omega : l + (I.card - l) ≤ I.card) h
  have he : Last.Lev.res I l (inclusionMean k g) =
      Last.Lev.D I l (I.card - l) (Last.Lev.D I (I.card - l) k (Last.Lev.res I k g)) := by
    rw [Last.Lev.D_res, Last.Lev.D_res]
    apply Last.Lev.res_congr
    intro X hX
    have hX' := mem_powersetCard.mp hX
    have hc : (I \ X).card = I.card - l := by rw [card_sdiff_of_subset hX'.1, hX'.2]
    rw [Last.Lev.dis_apply, ← hc, powersetCard_self, expect_singleton,
      inclusion_disjoint_complement hX'.1, Last.disMean_eq]
  rw [he]
  exact ht

/-- The adjoint Markov kernel, averaging over supersets of the small set. -/
noncomputable def inclusionAdjoint (I : Finset α) (l : ℕ) (g : Finset α → ℝ)
    (X : Finset α) : ℝ :=
  Last.Lev.realExpect ((I.powersetCard l).filter (fun Y => X ⊆ Y)) g

private theorem inclusionAdjoint_apply (I : Finset α) (l : ℕ) (g : Finset α → ℝ)
    (X : Finset α) : inclusionAdjoint I l g X =
      (𝔼 Y ∈ (I.powersetCard l).filter (fun Y => X ⊆ Y), g Y) := rfl

theorem inclusionAdjoint_complement {I X : Finset α} (hX : X ⊆ I) {l : ℕ}
    (hl : l ≤ I.card) (g : Finset α → ℝ) :
    inclusionAdjoint I l g X = Last.disMean I (I.card - l) (fun Y => g (I \ Y)) X := by
  rw [Last.disMean_eq, Last.Lev.dis_apply]
  rw [inclusionAdjoint_apply]
  apply Finset.expect_equiv (complementEquiv I)
  · intro Y
    rw [mem_filter]
    by_cases hY : Y ⊆ I
    · rw [complementEquiv_apply hY, mem_powersetCard, mem_powersetCard, card_sdiff_of_subset hY]
      have hcard := card_le_card hY
      have hle : Y.card = l ↔ I.card - Y.card = I.card - l := by omega
      simp only [hY, true_and, hle, subset_sdiff]
      rw [and_assoc]
      have hdis : Disjoint (I \ Y) X ↔ X ⊆ Y := by
        rw [Finset.disjoint_left]
        constructor
        · intro h a ha
          by_contra hY
          exact h (mem_sdiff.mpr ⟨hX ha,hY⟩) ha
        · intro ha a hY haX
          exact (mem_sdiff.mp hY).2 (ha haX)
      simp [hdis, sdiff_subset, and_comm]
    · have hn : Y ∉ (I \ X).powersetCard (I.card - l) := fun h =>
        hY ((mem_powersetCard.mp h).1.trans sdiff_subset)
      simp [complementEquiv, hY, hn, mem_powersetCard]
  · intro Y hY
    have hs := (mem_powersetCard.mp (mem_filter.mp hY).1).1
    rw [complementEquiv_apply hs, Finset.sdiff_sdiff_eq_self hs]

/-- The inclusion adjoint has the squared multiplier of paper 2.4(b). -/
theorem inclusion_adjoint_multiplier {I : Finset α} {k l i : ℕ} (hkl : k ≤ l) (hl : l ≤ I.card)
    {g : Finset α → ℝ} (hg : Last.Level I l i g) :
    Last.Lev.ms I k (inclusionAdjoint I l g) =
      ((k.descFactorial i : ℝ) * (I.card - l).descFactorial i /
        ((l.descFactorial i : ℝ) * (I.card - k).descFactorial i)) * Last.Lev.ms I l g := by
  let gc := fun Y => g (I \ Y)
  have hres : Last.Lev.res I (I.card - l) gc =
      Last.Lev.D I (I.card - l) l (Last.Lev.res I l g) := by
    rw [Last.Lev.D_res]
    apply Last.Lev.res_congr
    intro Y hY
    have hY' := mem_powersetCard.mp hY
    have hc : (I \ Y).card = l := by rw [card_sdiff_of_subset hY'.1, hY'.2]; omega
    rw [Last.Lev.dis_apply, ← hc, powersetCard_self, expect_singleton]
  have hgc : Last.Level I (I.card - l) i gc := by
    have hh := disjoint_preserves_degree (by omega : I.card - l + l ≤ I.card) (Last.Lev.level_mem hg)
    rw [← hres] at hh
    obtain ⟨⟨w, hw⟩, ho⟩ := Last.Lev.mem_level hh
    refine ⟨⟨w, fun X hx => (Last.Lev.ext_res gc hx).symm.trans (hw X hx)⟩, ?_⟩
    intro J hJ hJi
    refine (sum_congr rfl (fun X hx => (Last.Lev.ext_res gc (mem_filter.mp hx).1).symm)).trans
      (ho J hJ hJi)
  have hnorm : Last.Lev.ms I (I.card - l) gc = Last.Lev.ms I l g := by
    simp only [Last.Lev.ms_apply]
    symm
    apply Finset.expect_equiv (complementEquiv I) (complement_mem_iff hl)
    intro Y hY
    have hs := (mem_powersetCard.mp hY).1
    rw [complementEquiv_apply hs]
    simp [gc, Finset.sdiff_sdiff_eq_self hs]
  have hmean : Last.Lev.ms I k (inclusionAdjoint I l g) =
      Last.Lev.ms I k (Last.disMean I (I.card - l) gc) := by
    simp only [Last.Lev.ms_apply]
    apply expect_congr rfl
    intro X hX
    rw [inclusionAdjoint_complement (mem_powersetCard.mp hX).1 hl]
  rw [hmean, disjoint_multiplier (by omega : k + (I.card - l) ≤ I.card) hgc, hnorm]
  simp only [Last.fall, show I.card - (I.card - l) = l by omega, div_mul_div_comm]
  ring

/-- The upper bound on the squared multiplier in paper 2.4(b). -/
theorem inclusion_multiplier_le {m k l i : ℕ} (hkl : k ≤ l) (hl : l ≤ m) :
    (k.descFactorial i : ℝ) * (m - l).descFactorial i /
      ((l.descFactorial i : ℝ) * (m - k).descFactorial i) ≤ ((k : ℝ) / l) ^ i := by
  by_cases hl0 : l = 0
  · subst l
    have hk0 : k = 0 := by omega
    subst k
    cases i <;> simp
  have h₁ := Last.Lev.cf_le (M := l) (A := 0) (B := k) (j := i)
    (by omega) (by omega)
  have h₂ : (m - l).descFactorial i ≤ (m - k).descFactorial i :=
    Nat.descFactorial_le i (by omega)
  have h₂' : ((m - l).descFactorial i : ℝ) / (m - k).descFactorial i ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast h₂) (by positivity)
  rw [← div_mul_div_comm]
  calc
    _ ≤ ((k : ℝ) / l) ^ i * 1 := by
      apply mul_le_mul _ h₂' (by positivity) (by positivity)
      simpa [Last.Lev.cf] using h₁
    _ = _ := mul_one _

end WindowSlices
