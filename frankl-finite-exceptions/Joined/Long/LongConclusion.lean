module

public import Joined.Long.NewWidth
public import Joined.Long.OldWidth
public import Joined.Long.SlabWidth
public import Joined.Long.WidthRatio
public import Joined.Window.DiffuseReduction

@[expose] public section

/-! §33.6 and Theorem X2 from the rounding of the coefficients.

`Stmt_rounding` is the conclusion of §§33.4 and 33.5 along a sequence of
counterexamples. Everything after it is proved here from (20.1). -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

/-- The conclusion of §33.5: along a subsequence of counterexamples the signed
coefficients are close in square to an indicator. -/
def Stmt_rounding (δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), s.Base → s.Maximum → LocationCase s →
    s.Diffuse → LocationWidths s K → RelClose s K →
    ∀ q : (i : ℕ) → PrecisionScore (s.params i).n,
      PrecisionBound s K q → MinimalWidth s δ₀ K → LongScale s K q →
      (∀ i, ¬ IsBlock (s.params i) (s.family i)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        LittleO (fun i => roundingError (width (s.params (φ i)) (K (φ i))) (q (φ i)).coeff)
          (fun i => (s.params (φ i)).r * (q (φ i)).scale^2)

/-- §33.6: rounded coefficients contradict the minimality of the width. -/
theorem rounded_contradiction {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) (hL : LongScale s K q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/20)
    (hMin : MinimalWidth s δ K)
    (hR : LittleO (fun i => roundingError (width (s.params i) (K i)) (q i).coeff)
      (fun i => (s.params i).r * (q i).scale^2)) : False := by
  classical
  have hK := (location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl).1
  have hST := long_scale_tendsto hs hCase hLoc hL
  obtain ⟨C₀, hC₀, hProps⟩ := hq.1
  obtain ⟨c₀, C, -, -, hComp⟩ := location_rank_comparison hs hCase hLoc
  have hr0 (i : ℕ) : 0 < (s.params i).r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
  have hSum (i : ℕ) (h : (q i).scale^2 = (∑ x, ((q i).coeff x)^2) / (s.params i).r) :
      ∑ x, ((q i).coeff x)^2 = (s.params i).r * (q i).scale^2 := by
    have : ((s.params i).r : ℝ) ≠ 0 := by exact_mod_cast (hr0 i).ne'
    rw [h]; field_simp
  let good (i k : ℕ) : Prop := width (s.params i) k < (s.params i).n ∧
    |(k : ℝ) - K i| ≤ 4 * (q i).scale^2 ∧
    ∑ x, ((q i).coeff x - slabSign (width (s.params i) (K i)) (width (s.params i) k) x)^2 ≤
      2 * roundingError (width (s.params i) (K i)) (q i).coeff + 2 * (s.params i).r
  have hEx : ∀ᶠ i in atTop, ∃ k, good i k := by
    filter_upwards [hProps, hLoc.1, hq.2.1 (1/4) (by norm_num)] with i hProps hPure hSmall
    obtain ⟨hmono, -, hOut, -, -, hcross, -, hVar⟩ := hProps
    have hsum := hSum i hVar
    have hrr : (0 : ℝ) < (s.params i).r := by exact_mod_cast hr0 i
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hSmall
    obtain ⟨k, h₁, h₂, h₃⟩ := slab_width_of_rounding (s.params i) (K i) (q i).coeff (hr0 i)
      hPure.2 hmono hcross hOut (by
        rw [hsum]
        have := mul_le_mul_of_nonneg_left hSmall hrr.le
        linarith)
    refine ⟨k, h₁, ?_, h₃⟩
    rw [hsum] at h₂
    exact le_of_mul_le_mul_right (h₂.trans_eq (by ring)) hrr
  let K' : ℕ → ℕ := fun i => if h : ∃ k, good i k then h.choose else 0
  have hGood : ∀ᶠ i in atTop, good i (K' i) := hEx.mono fun i h => by
    simp only [K', dite_eq_left h]; exact h.choose_spec
  have hMove : ∀ᶠ i in atTop, |(K' i : ℝ) - K i| ≤ 4 * (q i).scale^2 :=
    hGood.mono fun _ h => h.2.1
  have hRel : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |(K' i : ℝ) - K i| ≤ ε * K i := by
    intro ε hε
    filter_upwards [hMove, hq.2.1 (ε/4) (by positivity)] with i h₁ h₂
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at h₂
    linarith
  have hPure' : PureWidths s K' := by
    filter_upwards [hGood, hRel (1/3) (by norm_num), hComp, hLoc.1] with i h₁ h₂ h₃ h₄
    refine ⟨?_, h₁.1⟩
    have h₅ : ((Split.pure (s.params i) (K i)).g : ℝ) = (s.params i).d - K i :=
      Nat.cast_sub h₄.1
    have h₆ : (K' i : ℝ) ≤ (s.params i).d := by
      have := h₃.2.2.1
      rw [h₅] at this
      linarith [(abs_le.mp h₂).2]
    exact_mod_cast h₆
  have hLoc' : LocationWidths s K' := by
    refine location_widths_of_close hs hLoc hK hPure' (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [hRel (ε/2) (by positivity), hK.eventually_ge_atTop 1] with i h hk
    have hkr : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i from hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hkr]
    refine h.trans_lt (mul_lt_mul_of_pos_right (by linarith) hkr)
  have hErr : LittleO (fun i => ∑ x, ((q i).coeff x -
      slabSign (width (s.params i) (K i)) (width (s.params i) (K' i)) x)^2)
      (fun i => (s.params i).r * (q i).scale^2) := by
    intro ε hε
    filter_upwards [hGood, hR (ε/4) (by positivity),
      ((tendsto_pow_atTop (two_ne_zero)).comp hST).eventually_ge_atTop (4/ε)] with i h₁ h₂ h₃
    have hrr : (0 : ℝ) < (s.params i).r := by exact_mod_cast hr0 i
    have h₃' : 4 / ε ≤ (q i).scale^2 := h₃
    have h₄ : 4 ≤ (q i).scale^2 * ε := (div_le_iff₀ hε).mp h₃'
    have h₅ := mul_le_mul_of_nonneg_left h₄ hrr.le
    have h₆ : 0 ≤ (s.params i).r * (q i).scale^2 := by positivity
    rw [abs_of_nonneg h₆] at h₂ ⊢
    rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    have := (le_abs_self _).trans h₂
    linarith [h₁.2.2]
  have hNew := new_transition_small hs hCase hLoc hLoc' hq hL hMove hErr hδ
  have hOld := old_transition_large hs hCase hLoc hq hL hδ hδ'
  refine hMin id strictMono_id (4 * 400^2) (by norm_num) K' hPure' ?_ ?_
  · filter_upwards [hMove, hOld, long_scale_le hq 1 one_pos] with i h₁ h₂ h₃
    have := pow_le_pow_left₀ (by linarith [h₃.1] : 0 ≤ (q i).scale / 400) h₂ 2
    simp only [id]
    linarith
  · intro ε hε
    filter_upwards [hNew (ε/400) (by positivity), hOld, long_scale_le hq 1 one_pos] with i h₁ h₂ h₃
    refine (show |ShortWidth s δ K' i| ≤ _ from h₁).trans ?_
    rw [abs_of_nonneg h₃.1]
    calc _ = ε * ((q i).scale / 400) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₂.trans (le_abs_self _)) hε.le

/-- Theorem X2 from the rounding statement. -/
theorem X2_of_rounding {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20) (h : Stmt_rounding δ₀) :
    Stmt_X2 δ₀ := by
  intro s K hs hm hCase hDiff hLoc hClose q hq hMin hL
  by_contra hcon
  obtain ⟨ψ, hψ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hcon)
  have hs' := Sequence.base_subseq hs hψ
  have hCase' := locationCase_subseq hCase hψ
  have hLoc' := LocationWidths.subseq hLoc hψ
  have hq' := PrecisionBound.subseq hq hψ
  have hMin' := MinimalWidth.subseq hMin hψ
  have hL' : LongScale (s.subseq ψ) (K ∘ ψ) (fun i => q (ψ i)) := hψ.tendsto_atTop.eventually hL
  obtain ⟨φ, hφ, hR⟩ := h (s.subseq ψ) (K ∘ ψ) hs' (Sequence.maximum_subseq hm ψ) hCase'
    (Sequence.diffuse_subseq hDiff hψ) hLoc' (RelClose.subseq hClose hψ) _ hq' hMin' hL' hBad
  exact rounded_contradiction (Sequence.base_subseq hs' hφ) (locationCase_subseq hCase' hφ)
    (LocationWidths.subseq hLoc' hφ) (PrecisionBound.subseq hq' hφ)
    (hφ.tendsto_atTop.eventually hL') hδ hδ' (MinimalWidth.subseq hMin' hφ) hR

end WindowLong
