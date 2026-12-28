module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators NNReal

namespace Window.Pairs

private theorem survival_telescopes (f : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ i ∈ Icc a b, (f i - f (i + 1))) = f a - f (b + 1) := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have hs : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), ih]
    ring

/-- The decreasing majorant of the aggregate-averaged trial success rates
of §32.4 is realized by a nonnegative finite cutoff law. Every decreasing
true survival profile dominating the trial rates also dominates this law.
The bounds are over the clip, with unit mass forced at its bottom. -/
theorem trial_certified_majorant (a b : ℤ) (hab : a ≤ b)
    (p : ℤ → ℝ≥0) (hbot : p a = 1) (hp : ∀ i ∈ Icc a b, p i ≤ 1) :
    let s (i : ℤ) := (Icc i b).sup p
    let μ (i : ℤ) : ℝ := (s i : ℝ) - (s (i + 1) : ℝ)
    (∀ i ∈ Icc a b, 0 ≤ μ i) ∧
    (∑ i ∈ Icc a b, μ i) = 1 ∧
    (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) = (s z : ℝ) ∧ p z ≤ s z) ∧
    (∀ u : ℤ → ℝ≥0, Antitone u → (∀ i ∈ Icc a b, p i ≤ u i) →
      ∀ z ∈ Icc a b, s z ≤ u z) := by
  intro s μ
  have hanti : Antitone s := by
    intro i j hij
    exact Finset.sup_mono (fun k hk => mem_Icc.mpr
      ⟨hij.trans (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩)
  have htop : s (b + 1) = 0 := by
    have h : Icc (b + 1) b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hh := mem_Icc.mp hk
      omega
    simp [s]
  have ha : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hsbot : s a = 1 := le_antisymm (Finset.sup_le hp)
    (by simpa only [hbot] using (Finset.le_sup (f := p) ha))
  have hsurv (z : ℤ) (hz : z ≤ b) : (∑ i ∈ Icc z b, μ i) = (s z : ℝ) := by
    have h := survival_telescopes (fun i => (s i : ℝ)) z b hz
    simpa only [μ, htop, NNReal.coe_zero, sub_zero] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _
    exact sub_nonneg.mpr (by exact_mod_cast hanti (show i ≤ i + 1 by omega))
  · simpa only [hsbot, NNReal.coe_one] using hsurv a hab
  · intro z hz
    exact ⟨hsurv z (mem_Icc.mp hz).2,
      Finset.le_sup (mem_Icc.mpr ⟨le_rfl, (mem_Icc.mp hz).2⟩)⟩
  · intro u hu htest z hz
    exact Finset.sup_le fun i hi =>
      (htest i (mem_Icc.mpr ⟨(mem_Icc.mp hz).1.trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩)).trans
        (hu (mem_Icc.mp hi).1)

/-- Even with rank-dependent trial weights the majorant retains the tail
bounds: a decreasing positive-tail envelope controls the majorant from
above, and the unmodified trial failure controls it from below. -/
theorem trial_majorant_tail_bounds (a b : ℤ) (hab : a ≤ b)
    (p U : ℤ → ℝ≥0) (hbot : p a = 1) (hp : ∀ i ∈ Icc a b, p i ≤ 1)
    (hU : Antitone U) (hupper : ∀ i ∈ Icc a b, p i ≤ U i)
    (z : ℤ) (hz : z ∈ Icc a b) :
    let s (i : ℤ) := (Icc i b).sup p
    (s z : ℝ) ≤ U z ∧ 1 - (s z : ℝ) ≤ 1 - (p z : ℝ) := by
  obtain ⟨_, _, hlo, hhi⟩ := trial_certified_majorant a b hab p hbot hp
  exact ⟨by exact_mod_cast hhi U hU hupper z hz,
    sub_le_sub_left (by exact_mod_cast (hlo z hz).2) 1⟩

end Window.Pairs
