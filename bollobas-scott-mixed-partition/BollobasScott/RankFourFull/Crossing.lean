module

public import Mathlib.Topology.Order.IntermediateValue
public import BollobasScott.RankFourFull.Fair

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ}

/-- The first nonnegative point with nonpositive difference.
If the difference starts nonpositive the point is zero. -/
private lemma first (f : ℝ → ℝ) (ct : ContinuousOn f (Set.Icc 0 1))
    (last : f 1 < 0) :
    ∃ p ∈ Set.Ico (0:ℝ) 1, f p ≤ 0 ∧ (0 ≤ f 0 → f p = 0) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ 0 → p ≤ t := by
  by_cases z : f 0 ≤ 0
  · exact ⟨0,⟨le_rfl,zero_lt_one⟩,z,fun h => le_antisymm z h,fun _ h _ => h.1⟩
  let R := Set.Icc (0:ℝ) 1 ∩ {t | f t = 0}
  have root (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : f t ≤ 0) :
      ∃ x ∈ R, x ≤ t := by
    have sub : Set.Icc 0 t ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl ht.2
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc' ht.1 (ct.mono sub)
      (show (0:ℝ) ∈ Set.Icc (f t) (f 0) from ⟨h,(lt_of_not_ge z).le⟩)
    exact ⟨x,⟨sub hx,e⟩,hx.2⟩
  obtain ⟨x,hx,_⟩ := root 1 ⟨zero_le_one,le_rfl⟩ last.le
  have cp : IsCompact R := isCompact_Icc.of_isClosed_subset
    (ct.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0)))
    Set.inter_subset_left
  obtain ⟨p,hp,min⟩ := cp.exists_isMinOn ⟨x,hx⟩ continuous_id.continuousOn
  have eq : f p = 0 := hp.2
  have ne : p ≠ 1 := fun e => last.ne (e ▸ eq)
  refine ⟨p,⟨hp.1.1,lt_of_le_of_ne hp.1.2 ne⟩,eq.le,fun _ => eq,?_⟩
  intro t ht h
  obtain ⟨y,hy,le⟩ := root t ht h
  exact (show p ≤ y from min hy).trans le

omit [Fintype ι] in
lemma reverse_flip (i : ι) (s : State ι) : reverse (flip i s) = flip i (reverse s) := by
  funext j
  by_cases e : j = i <;> simp [reverse,flip,e]

omit [Fintype ι] in
/-- Select a crossing monotonically even if the zero set has intervals
or multiple components. Only the positive half of each path is searched. -/
theorem select_crossing (D : State ι → ℝ → ℝ)
    (ct : ∀ s, ContinuousOn (D s) (Set.Icc 0 1))
    (last : ∀ s, D s 1 < 0)
    (sym : ∀ s t, D (reverse s) t = -D s (-t))
    (order : ∀ i s, s i = 0 → ∀ t ∈ Set.Icc (0:ℝ) 1, D (flip i s) t ≤ D s t) :
    ∃ x : State ι → ℝ, (∀ s, |x s| < 1) ∧ (∀ s, D s (x s) = 0) ∧
      (∀ s, x (reverse s) = -x s) ∧ ∀ i s, 0 ≤ deriv i x s := by
  choose p mem val zero small using fun s => first (D s) (ct s) (last s)
  let x := fun s => p s - p (reverse s)
  have z (s) (hs : D s 0 ≤ 0) : p s = 0 :=
    le_antisymm (small s 0 ⟨le_rfl,zero_le_one⟩ hs) (mem s).1
  have odd (s) : x (reverse s) = -x s := by simp [x,reverse_twice]
  have half (s) (hs : 0 ≤ D s 0) : D s (x s) = 0 := by
    have hr : D (reverse s) 0 ≤ 0 := by rw [sym,neg_zero]; exact neg_nonpos.mpr hs
    rw [show x s = p s by simp [x,z _ hr]]
    exact zero s hs
  have inc (i) (s : State ι) (hi : s i = 0) : p (flip i s) ≤ p s :=
    small _ _ ⟨(mem s).1,(mem s).2.le⟩ ((order i s hi (p s)
      ⟨(mem s).1,(mem s).2.le⟩).trans (val s))
  have incx (i) (s : State ι) (hi : s i = 0) : x (flip i s) ≤ x s := by
    have rev : reverse (flip i s) i = 0 := by simp [reverse,flip,hi]
    have le := inc i _ rev
    rw [reverse_flip,flip_twice,← reverse_flip] at le
    exact sub_le_sub (inc i s hi) le
  refine ⟨x,?_,?_,odd,?_⟩
  · intro s
    unfold x
    rw [abs_lt]
    constructor <;> linarith only [(mem s).1,(mem s).2,(mem (reverse s)).1,(mem (reverse s)).2]
  · intro s
    rcases le_total 0 (D s 0) with h|h
    · exact half s h
    have a := half (reverse s) (by rw [sym,neg_zero]; exact neg_nonneg.mpr h)
    simpa only [odd,sym,neg_neg,neg_eq_zero] using a
  · intro i s
    by_cases e : s i = 0
    · simp only [deriv,spin,e,ite_true]
      linarith only [incx i s e]
    have a := incx i (flip i s) (by
      have q : s i = 1 := by omega
      simp [flip,q])
    rw [flip_twice] at a
    simp only [deriv,spin,e,ite_false]
    linarith only [a]

omit [Fintype ι] in
/-- For a failed red/blue search, the fair-state bound forces nonzero
feedback. The crossing supplies all feedback hypotheses to fixed_of_family. -/
theorem failed_crossing (R : State ι → ℝ → ℝ) (T : ℝ)
    (ct : ∀ s, ContinuousOn (R s) (Set.Icc (-1) 1))
    (last : ∀ s, R s 1 ≤ T)
    (inc : ∀ i s, s i = 0 → ∀ t, |t| ≤ 1 → R (flip i s) t ≤ R s t)
    (fair : ∃ s, R s 0 ≤ T)
    (bad : ∀ s t, |t| ≤ 1 → R s t ≤ T → T < R (reverse s) (-t)) :
    ∃ x : State ι → ℝ, (∀ s, |x s| < 1) ∧ (∀ s, R s (x s) = R (reverse s) (-x s)) ∧
      (∀ s, T < R s (x s)) ∧ (∀ s, x (reverse s) = -x s) ∧
      (∀ s, |tilt (x s)| ≤ 237/500) ∧ (∃ s, tilt (x s) ≠ 0) ∧
      (∀ s, tilt (x (reverse s)) = -tilt (x s)) ∧
      ∀ i s, 0 ≤ deriv i (fun t => tilt (x t)) s := by
  let D := fun s t => R s t - R (reverse s) (-t)
  have c (s) : ContinuousOn (D s) (Set.Icc 0 1) := by
    have sub : Set.Icc 0 1 ⊆ Set.Icc (-1:ℝ) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl
    exact ((ct s).mono sub).sub ((ct (reverse s)).comp continuous_neg.continuousOn
      (fun t ht => ⟨by linarith only [ht.2],by linarith only [ht.1]⟩))
  have l (s) : D s 1 < 0 := sub_neg.mpr ((last s).trans_lt (bad s 1 (by norm_num) (last s)))
  have sym (s t) : D (reverse s) t = -D s (-t) := by simp [D,reverse_twice]
  have mo (i) (s : State ι) (hi : s i = 0) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      D (flip i s) t ≤ D s t := by
    have cap : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have a := inc i (reverse (flip i s)) (by simp [reverse,flip,hi]) (-t) (by rwa [abs_neg])
    rw [reverse_flip,flip_twice,← reverse_flip] at a
    exact sub_le_sub (inc i s hi t cap) a
  obtain ⟨x,hx,root,odd,mono⟩ := select_crossing D c l sym mo
  have eq (s) : R s (x s) = R (reverse s) (-x s) := sub_eq_zero.mp (root s)
  have strict (s) : T < R s (x s) := by
    by_contra! h
    exact (bad s (x s) (hx s).le h).not_ge ((eq s).symm.le.trans h)
  refine ⟨x,hx,eq,strict,odd,fun s => tilt_bound (hx s).le,?_,
    fun s => by rw [odd,tilt_neg],tilt_increasing x mono⟩
  obtain ⟨s,hs⟩ := fair
  refine ⟨s,fun z => (strict s).not_ge ?_⟩
  rwa [tilt_mono.injective (z.trans (show (0:ℝ) = tilt 0 by norm_num [tilt]))]

end
end BollobasScott.RankFour.Full
