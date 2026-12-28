module

public import Joined.Inclusion

@[expose] public section

universe u v w

open Finset WindowSlices
open scoped BigOperators

namespace WindowTree

variable {α : Type u} [decAlpha : DecidableEq α]

private theorem level_of_restriction {I : Finset α} {k i : ℕ} {f : Finset α → ℝ}
    (h : Last.Lev.res I k f ∈ Last.Lev.L I k i) : Last.Level I k i f := by
  obtain ⟨⟨w, hw⟩, ho⟩ := Last.Lev.mem_level h
  refine ⟨⟨w, fun X hx => (Last.Lev.ext_res f hx).symm.trans (hw X hx)⟩, ?_⟩
  intro J hJ hi
  refine (sum_congr rfl ?_).trans (ho J hJ hi)
  intro X hx
  exact (Last.Lev.ext_res f (mem_filter.mp hx).1).symm

private theorem complement_restrict_level {I : Finset α} {l i : ℕ} {f : Finset α → ℝ}
    (hl : l ≤ I.card) (hf : Last.Level I l i f) :
    Last.Level I (I.card-l) i (fun Y => f (I \ Y)) := by
  apply level_of_restriction
  have he : Last.Lev.res I (I.card-l) (fun Y => f (I \ Y)) =
      Last.Lev.D I (I.card-l) l (Last.Lev.res I l f) := by
    rw [Last.Lev.D_res]
    apply Last.Lev.res_congr
    intro Y hY
    have hY' := mem_powersetCard.mp hY
    have hc : (I \ Y).card = l := by rw [card_sdiff_of_subset hY'.1, hY'.2]; omega
    rw [Last.Lev.dis_apply, ← hc, powersetCard_self, expect_singleton]
  rw [he]
  exact disjoint_preserves_degree (by omega) (Last.Lev.level_mem hf)

/- The complement bijection is adapted from earlier work on this problem. -/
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

private theorem inclusionAdjoint_complement {I X : Finset α} (hX : X ⊆ I) {l : ℕ}
    (hl : l ≤ I.card) (g : Finset α → ℝ) :
    inclusionAdjoint I l g X = Last.disMean I (I.card - l) (fun Y => g (I \ Y)) X := by
  rw [Last.disMean_eq, Last.Lev.dis_apply]
  change (𝔼 Y ∈ (I.powersetCard l).filter (fun Y => X ⊆ Y), g Y) = _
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

private theorem adjoint_restrict_level {I : Finset α} {k l i : ℕ}
    (hkl : k ≤ l) (hl : l ≤ I.card) {f : Finset α → ℝ}
    (hf : Last.Level I l i f) : Last.Level I k i (inclusionAdjoint I l f) := by
  apply level_of_restriction
  have h := complement_restrict_level hl hf
  have he : Last.Lev.res I k (inclusionAdjoint I l f) =
      Last.Lev.D I k (I.card-l) (Last.Lev.res I (I.card-l) (fun Y => f (I \ Y))) := by
    rw [Last.Lev.D_res]
    apply Last.Lev.res_congr
    intro X hx
    rw [← Last.disMean_eq]
    exact inclusionAdjoint_complement (mem_powersetCard.mp hx).1 hl f
  rw [he]
  exact disjoint_preserves_degree (by omega) (Last.Lev.level_mem h)

/-- Choose a uniform doubled set through the row, then choose a fresh
uniform row in the doubled set. -/
noncomputable def repartitionStep (I : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    Finset α → ℝ := inclusionAdjoint I (2*k) (inclusionMean k f)

/-- A fresh split is the composition of the two disjointness
operators across the complement of the doubled slice. -/
theorem repartition_step_level_value {α : Type u} [DecidableEq α] {I : Finset α} {k i : ℕ}
    (h : 2*k ≤ I.card) {f : Finset α → ℝ} (hf : Last.Level I k i f)
    {X : Finset α} (hx : X ∈ I.powersetCard k) :
    repartitionStep I k f X =
      ((k.descFactorial i : ℝ) * (I.card-2*k).descFactorial i /
        (((2*k).descFactorial i : ℝ) * (I.card-k).descFactorial i)) * f X := by
  let B := I.card-2*k
  let g := fun Y => inclusionMean k f (I \ Y)
  have hres : Last.Lev.res I B g = Last.Lev.D I B k (Last.Lev.res I k f) := by
    rw [Last.Lev.D_res]
    apply Last.Lev.res_congr
    intro Y _
    rw [← Last.disMean_eq,Last.disMean_eq,Last.Lev.dis_apply]
    rfl
  have he : Last.Lev.res I k (repartitionStep I k f) =
      Last.Lev.D I k B (Last.Lev.D I B k (Last.Lev.res I k f)) := by
    rw [← hres,Last.Lev.D_res]
    apply Last.Lev.res_congr
    intro Y hy
    unfold repartitionStep
    rw [inclusionAdjoint_complement (mem_powersetCard.mp hy).1 h,Last.disMean_eq]
  rw [Last.Lev.DD_scalar (by dsimp [B]; omega) (Last.Lev.level_mem hf)] at he
  have hp := congrArg (fun u : Last.Lev.E I k => u ⟨X,hx⟩) he
  simp only [Last.Lev.res_apply,PiLp.smul_apply,smul_eq_mul] at hp
  rw [hp]
  simp only [Last.Lev.tsq,Last.Lev.cf,B,show I.card-(I.card-2*k) = 2*k by omega,div_mul_div_comm]
  congr 1
  ring

private theorem repartition_level {I : Finset α} {k i : ℕ} (hcap : 2*k ≤ I.card)
    {f : Finset α → ℝ} (hf : Last.Level I k i f) : Last.Level I k i (repartitionStep I k f) :=
  adjoint_restrict_level (by omega) hcap
    (level_of_restriction (inclusion_preserves_degree (by omega) hcap hf))

private theorem repartition_one_squared {I : Finset α} {k i : ℕ} (hk : 0 < k)
    (hcap : 2*k ≤ I.card) {f : Finset α → ℝ} (hf : Last.Level I k i f) :
    Last.Lev.ms I k (repartitionStep I k f) ≤ ((1/2 : ℝ)^i)^2 * Last.Lev.ms I k f := by
  have hki : k ≤ 2*k := by omega
  have hL := level_of_restriction (inclusion_preserves_degree hki hcap hf)
  unfold repartitionStep
  rw [inclusion_adjoint_multiplier hki hcap hL, inclusion_multiplier hki hcap hf, ← mul_assoc]
  have hm := inclusion_multiplier_le (i := i) hki hcap
  have hratio : ((k : ℝ) / ((2*k : ℕ) : ℝ)) = 1/2 := by
    push_cast
    field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']
  rw [hratio] at hm
  have hx : 0 ≤ ((k.descFactorial i : ℝ) * (I.card - 2*k).descFactorial i /
        (((2*k).descFactorial i : ℝ) * (I.card - k).descFactorial i)) := by positivity
  have hf0 : 0 ≤ Last.Lev.ms I k f := by
    rw [Last.Lev.ms_apply]
    exact expect_nonneg fun X _ => sq_nonneg (f X)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hm hm hx (by positivity)).trans_eq (by ring)) hf0

/-- After any number of fresh repartitions, a degree-`i` component has
squared mean at most its initial squared mean times `(2⁻ⁱ)^(2a)`. -/
theorem repartition_iterate_squared {I : Finset α} {k i : ℕ} (hk : 0 < k)
    (hcap : 2*k ≤ I.card) (a : ℕ) {f : Finset α → ℝ} (hf : Last.Level I k i f) :
    Last.Lev.ms I k ((repartitionStep I k)^[a] f) ≤
      ((1/2 : ℝ)^i)^(2*a) * Last.Lev.ms I k f := by
  have hlevel (j : ℕ) : Last.Level I k i ((repartitionStep I k)^[j] f) := by
    induction j with
    | zero => exact hf
    | succ j ih => rw [Function.iterate_succ_apply']; exact repartition_level hcap ih
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    refine (repartition_one_squared hk hcap (hlevel a)).trans ?_
    calc
      _ ≤ ((1/2 : ℝ)^i)^2 * (((1/2 : ℝ)^i)^(2*a) * Last.Lev.ms I k f) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, ← pow_add, show 2+2*a = 2*(a+1) by omega]

end WindowTree
