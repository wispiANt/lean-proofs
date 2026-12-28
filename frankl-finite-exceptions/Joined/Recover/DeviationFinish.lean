module

public import Mathlib.Tactic
public import Joined.Recover.Statements
public import Joined.Window.Diagonal

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

/-- Domination of the block bounds the missing side of the symmetric
difference by the extra side, as used at the end of §10. -/
theorem relDistance_of_extra {n : ℕ} (D C : Family n) (hdom : C.card ≤ D.card)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hextra : ((D \ C).card : ℝ) ≤ ε * D.card) :
    (relDistance D C : ℝ) ≤ 4 * ε * C.card := by
  have hD := card_sdiff_add_card_inter D C
  have hC := card_sdiff_add_card_inter C D
  rw [inter_comm C D] at hC
  have hmiss : (C \ D).card ≤ (D \ C).card := by omega
  have hsmall : (D \ C).card + C.card ≥ D.card := by omega
  have hsmall' : (D.card : ℝ) ≤ (D \ C).card + C.card := by exact_mod_cast hsmall
  have hcard : (D.card : ℝ) ≤ 2 * C.card := by
    have hprod := mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α := ℝ) D.card)
    linarith
  have hsum : relDistance D C ≤ (D \ C).card + (C \ D).card := card_union_le _ _
  have hsum' : (relDistance D C : ℝ) ≤ (D \ C).card + (C \ D).card := by
    exact_mod_cast hsum
  have hmiss' : ((C \ D).card : ℝ) ≤ (D \ C).card := by exact_mod_cast hmiss
  have hεcard := mul_le_mul_of_nonneg_left hcard hε
  linarith

/-- Assemble the sequential conclusion of G2 once the final finite
one-sided estimate and the width estimate hold for every tolerance. -/
theorem deviation_recovery_of_tolerances (s : Sequence) (hs : s.Base)
    (hfinite : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ J : ℕ,
      J ≤ (s.params i).d ∧ width (s.params i) J < (s.params i).n ∧
      |(width (s.params i) J : ℝ) / (s.params i).w - 1| ≤ ε ∧
      (((s.family i) \ block (s.params i) J).card : ℝ) ≤ ε * (s.family i).card) :
    ∃ K : ℕ → ℕ, PureWidths s K ∧ RelClose s K ∧
      Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1) := by
  classical
  let e (q : ℕ) : ℝ := 1 / ((q : ℝ) + 1)
  have hepos (q : ℕ) : 0 < e q := by dsimp [e]; positivity
  let Good (q i J : ℕ) : Prop :=
    J ≤ (s.params i).d ∧ width (s.params i) J < (s.params i).n ∧
      |(width (s.params i) J : ℝ) / (s.params i).w - 1| ≤ e q ∧
      (((s.family i) \ block (s.params i) J).card : ℝ) ≤ e q * (s.family i).card
  let x (q i : ℕ) : ℝ := if ∃ J, Good q i J then 0 else 1
  have hx (q : ℕ) : Tendsto (x q) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hfinite (e q) (hepos q)] with i hi
    have hgood : ∃ J, Good q i J := hi
    simp [x, hgood]
  obtain ⟨q, hq, hxq⟩ := exists_slow_diagonal x hx
  have hex : ∀ᶠ i in atTop, ∃ J, Good (q i) i J := by
    have h := hxq.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h] with i hi
    by_contra hn
    norm_num [x, hn] at hi
  let K (i : ℕ) : ℕ := if h : ∃ J, Good (q i) i J then h.choose else 0
  have hK : ∀ᶠ i in atTop, Good (q i) i (K i) := by
    filter_upwards [hex] with i hi
    simpa only [K, dite_eq_left hi] using hi.choose_spec
  have he : Tendsto (fun i => e (q i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hq
  refine ⟨K, hK.mono (fun i hi => ⟨hi.1, hi.2.1⟩), ?_, ?_⟩
  · intro ε hε
    have hbound := he.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 2) (ε / 4)
      by positivity))
    filter_upwards [hK, hbound] with i hi hei
    have hsmall := hei.le.trans (min_le_left _ _)
    have hscale : 4 * e (q i) ≤ ε := by linarith [hei.le.trans (min_le_right _ _)]
    have hdom := (hs.1 i).2.2.2.2.2.2 (K i) hi.2.1.le
    have hdis := relDistance_of_extra _ _ hdom (e (q i)) (hepos (q i)).le hsmall hi.2.2.2
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact hdis.trans (mul_le_mul_of_nonneg_right hscale (by positivity))
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hK, he.eventually (gt_mem_nhds hε)] with i hi hei
    rw [Real.dist_eq]
    exact hi.2.2.1.trans_lt hei

end Window.Recover
