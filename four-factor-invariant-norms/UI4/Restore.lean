module
public import UI4.Cutoff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open Finset Set Filter Recht.Two
open scoped Topology
namespace UI4

lemma decrease {g : ℝ → ℝ} {a b : ℝ} (s : Finset ℝ) (ab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ s → ∃ r ≤ (0 : ℝ), HasDerivAt g r x) :
    g b ≤ g a := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have h : AntitoneOn g (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hc
      · rw [interior_Icc]
        intro x hx
        obtain ⟨_,_,e⟩ := hd x hx (by simp)
        exact e.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        obtain ⟨r,l,e⟩ := hd x hx (by simp)
        rwa [e.deriv]
    exact h (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  | @insert t s _ ih =>
    by_cases h : t ∈ Ioo a b
    · apply le_trans (b := g t)
      · exact ih h.2.le (hc.mono (Icc_subset_Icc h.1.le le_rfl)) fun x hx e =>
          hd x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',e])
      · exact ih h.1.le (hc.mono (Icc_subset_Icc le_rfl h.2.le)) fun x hx e =>
          hd x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,e])
    exact ih ab hc fun x hx e => hd x hx (by
      have ne : x ≠ t := by rintro rfl; exact h hx
      simp [ne,e])

lemma excess_deriv {x t : ℝ} (h : t ≠ x) :
    HasDerivAt (fun s => max (x-s) 0) (-(if t < x then 1 else 0 : ℝ)) t := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [ite_eq_left h]
    apply ((hasDerivAt_id' t).const_sub x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact max_eq_left (sub_nonneg.mpr (le_of_lt hy))
  · rw [ite_eq_right h.not_gt,neg_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact max_eq_right (sub_nonpos.mpr (le_of_lt hy))

/-- Use the fourth power of the clipping height as parameter. Each active
direction has derivative budget one. Equality exhausts every such budget
throughout every open spectral interval. -/
theorem restore {d : Type*} [Fintype d] (f : d → ℝ) {k : ℕ} (hk : k ≤ Fintype.card d)
    {a b : ℝ} (ab : a ≤ b) (hi : ∀ i ∈ tops f hk, a ≤ f i)
    (lo : ∀ i ∉ tops f hk, f i ≤ a) (cap : ∀ i, f i ≤ b)
    (g : ℝ → ℝ) (v : d → ℝ → ℝ) (hc : ContinuousOn g (Icc a b)) (base : g a ≤ k*a)
    (hd : ∀ x ∈ Ioo a b, (∀ i, x ≠ f i) → HasDerivAt g (∑ i, v i x) x)
    (hv : ∀ x ∈ Ioo a b, (∀ i, x ≠ f i) → ∀ i, v i x ≤ if x < f i then 1 else 0) :
    g b ≤ fan f k ∧ (g b = fan f k → g a = k*a ∧
      ∀ x ∈ Ioo a b, (∀ i, x ≠ f i) → ∀ i, v i x = if x < f i then 1 else 0) := by
  classical
  let G := fun x => g x + ∑ i, max (f i-x) 0
  let r := fun x => (∑ i, v i x) + ∑ i, (-(if x < f i then 1 else 0 : ℝ))
  have C : ContinuousOn G (Icc a b) :=
    hc.add (continuous_finsetSum _ fun i _ => (continuous_const.sub continuous_id).max
      continuous_const).continuousOn
  have D (x) (hx : x ∈ Ioo a b) (ne : ∀ i, x ≠ f i) : HasDerivAt G (r x) x :=
    (hd x hx ne).add (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => max (f i-s) 0) (fun i _ => excess_deriv (ne i)))
  have mono : AntitoneOn G (Icc a b) := by
    intro s hs t ht st
    apply decrease (Finset.univ.image f) st (C.mono (Icc_subset_Icc hs.1 ht.2))
    intro x hx miss
    have ne (i) : x ≠ f i := fun e => miss (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
    have h : x ∈ Ioo a b := ⟨hs.1.trans_lt hx.1,hx.2.trans_le ht.2⟩
    refine ⟨r x,?_,D x h ne⟩
    simp only [r,sum_neg_distrib,← sub_eq_add_neg,sub_nonpos]
    exact sum_le_sum fun i _ => hv x h ne i
  have endpt : G b = g b := by
    simp [G,fun i => max_eq_right (sub_nonpos.mpr (cap i))]
  have m := mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  rw [endpt] at m
  have start : G a ≤ fan f k := by
    rw [fan_cutoff f hk hi lo]
    exact add_le_add_left base _
  refine ⟨m.trans start,fun eq => ?_⟩
  have flat := le_antisymm start (eq ▸ m : fan f k ≤ G a)
  constructor
  · rw [fan_cutoff f hk hi lo] at flat
    exact add_right_cancel flat
  intro x hx ne
  have loc : G =ᶠ[𝓝 x] (fun _ => G a) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have h := Ioo_subset_Icc_self hy
    exact (mono (left_mem_Icc.mpr ab) h h.1).antisymm
      (flat.le.trans (eq.ge.trans (endpt.ge.trans (mono h (right_mem_Icc.mpr ab) h.2))))
  have zero := (D x hx ne).unique ((hasDerivAt_const x (G a)).congr_of_eventuallyEq loc)
  simp only [r,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at zero
  intro i
  exact (sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => hv x hx ne j)).mp zero i (mem_univ _)

end UI4
