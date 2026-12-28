module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

/-- At a time in the positive clip, a finite strict jump path has the
same jump state at arbitrarily close rational times to its left.
The clip's left endpoint is included separately. -/
theorem strict_path_rational_approx {ι : Type*} [Fintype ι]
    (a b : ℝ) (t : ι → ℝ) (s ε : ℝ) (has : a < s) (hsb : s ≤ b) (hε : 0 < ε) :
    ∃ q : ℚ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ |s-(q:ℝ)| < ε ∧
      ∀ i, t i < (q : ℝ) ↔ t i < s := by
  classical
  let S := insert a ((Finset.univ.filter fun i => t i < s).image t)
  have hS : S.Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
  have hs (y : ℝ) (hy : y ∈ S) : y < s := by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact has
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hi).2
  have hm : S.max' hS < s := hs _ (Finset.max'_mem _ _)
  obtain ⟨q,hq,hqs⟩ := exists_rat_btwn (max_lt (sub_lt_self _ hε) hm)
  have hq' : S.max' hS < (q : ℝ) := (le_max_right _ _).trans_lt hq
  refine ⟨q,(Finset.le_max' S a (Finset.mem_insert_self _ _)).trans hq'.le,hqs.le.trans hsb,?_,?_⟩
  · rw [abs_of_pos (sub_pos.mpr hqs)]
    have h := (le_max_left (s-ε) (S.max' hS)).trans_lt hq
    linarith
  · intro i
    constructor
    · exact fun h => h.trans hqs
    · intro hi
      have hmem : t i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩))
      exact (Finset.le_max' S (t i) hmem).trans_lt hq'

/-- A bound on a finite strict jump path plus linear drift at rational
times and at the left endpoint holds on the closed clip. -/
theorem strict_path_bound_from_rationals {ι : Type*} [Fintype ι]
    (a b B d c : ℝ) (t w : ι → ℝ)
    (ha : |c+d*a+(∑ i, if t i < a then w i else 0)| ≤ B)
    (hq : ∀ q : ℚ, a ≤ (q : ℝ) → (q : ℝ) ≤ b →
      |c+d*(q:ℝ)+(∑ i, if t i < (q:ℝ) then w i else 0)| ≤ B)
    (s : ℝ) (hs : s ∈ Set.Icc a b) :
    |c+d*s+(∑ i, if t i < s then w i else 0)| ≤ B := by
  rcases hs.1.eq_or_lt with rfl | h
  · exact ha
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨q,hqa,hqb,hclose,ht⟩ := strict_path_rational_approx a b t s (ε/(1+|d|))
      h hs.2 (div_pos hε (by positivity))
    have he : c+d*s+(∑ i, if t i < s then w i else 0) =
        (c+d*(q:ℝ)+(∑ i, if t i < (q:ℝ) then w i else 0))+d*(s-(q:ℝ)) := by
      simp only [ht]
      ring
    have hdiff : |d*(s-(q:ℝ))| ≤ ε := by
      rw [abs_mul]
      have h₁ : |d| ≤ 1+|d| := by linarith
      have h₂ := mul_le_mul h₁ hclose.le (abs_nonneg _) (by positivity : 0 ≤ 1+|d|)
      exact h₂.trans_eq (by field_simp [show (1+|d|:ℝ) ≠ 0 by positivity])
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (hq q hqa hqb) hdiff)

/-- A uniform moment bound for finite grids extends to the supremum of
all the measurable observations at countably many grid locations. -/
theorem countable_path_supremum_integral {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) (F : I → Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hF : ∀ i, Measurable (F i))
    (hgrid : ∀ s : Finset I, (∫⁻ x, ⨆ i : s, F i x ∂μ) ≤ C) :
    (∫⁻ x, ⨆ i, F i x ∂μ) ≤ C := by
  classical
  let G (s : Finset I) (x : Ω) := ⨆ i : s, F i x
  have hm : ∀ s, Measurable (G s) := fun s => Measurable.iSup fun i => hF i
  have hmono : Monotone G := by
    intro s t hst x
    exact iSup_le fun i => le_iSup (fun j : t => F j x) ⟨i,hst i.property⟩
  have he (x : Ω) : (⨆ i, F i x) = ⨆ s, G s x := by
    apply le_antisymm
    · exact iSup_le fun i => le_iSup_of_le ({i} : Finset I)
        (le_iSup (fun j : ({i} : Finset I) => F j x) ⟨i,Finset.mem_singleton_self _⟩)
    · exact iSup_le fun s => iSup_le fun i : s => le_iSup (fun j => F j x) i.val
  simp_rw [he]
  rw [lintegral_iSup_directed_of_measurable hm hmono.directed_le]
  exact iSup_le hgrid

end
end WindowMerge
