module

public import Joined.Tree.LastPassing
public import Joined.Tree.PositionProduct
public import Joined.Tree.TreeRoot

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Two private continuations from the same row at a common rank
differ in at most the number of labels added or removed from that row. -/
theorem continuation_position_distance (base X Y : Finset α) (hcard : X.card = Y.card)
    (hnest : (base ⊆ X ∧ base ⊆ Y) ∨ (X ⊆ base ∧ Y ⊆ base)) :
    (X \ Y).card ≤ (X.card-base.card)+(base.card-X.card) := by
  rcases hnest with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h : X \ Y ⊆ X \ base := fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (hy h)⟩
    exact (card_le_card h).trans (by rw [card_sdiff_of_subset hx]; omega)
  · have h : X \ Y ⊆ base \ Y := fun x h =>
      mem_sdiff.mpr ⟨hx (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    exact (card_le_card h).trans (by rw [card_sdiff_of_subset hy,← hcard]; omega)

omit [DecidableEq α] in
/-- A cutoff-sum comparison is equivalent to finding a passing split.
This permits comparison of the tests at fixed ranks, before selecting
either of the stopping ranks. -/
theorem cutoff_sum_iff_passing_split (lo₁ hi₁ lo₂ hi₂ z : ℤ)
    (hlo₁ : lo₁ ≤ hi₁) (hlo₂ : lo₂ ≤ hi₂) (hlo : lo₁+lo₂ ≤ z)
    (P Q : ℤ → Prop)
    (hp : ∀ i j, lo₁ < i → i ≤ j → j ≤ hi₁ → P j → P i)
    (hq : ∀ i j, lo₂ < i → i ≤ j → j ≤ hi₂ → Q j → Q i) :
    z ≤ lastPassing lo₁ hi₁ P + lastPassing lo₂ hi₂ Q ↔
      ∃ i ∈ Icc lo₁ hi₁, ∃ j ∈ Icc lo₂ hi₂,
        i+j = z ∧ (i = lo₁ ∨ P i) ∧ (j = lo₂ ∨ Q j) := by
  let x := lastPassing lo₁ hi₁ P
  let y := lastPassing lo₂ hi₂ Q
  have hx := lastPassing_bounds hlo₁ P
  have hy := lastPassing_bounds hlo₂ Q
  change z ≤ x+y ↔ _
  have pass_iff {l h : ℤ} {F : ℤ → Prop} (hlh : l ≤ h) (t : ℤ) (ht : t ∈ Icc l h)
      (hF : ∀ i j, l < i → i ≤ j → j ≤ h → F j → F i) :
      (t = l ∨ F t) ↔ t ≤ lastPassing l h F := by
    by_cases he : t = l
    · subst t
      exact iff_of_true (Or.inl rfl) (lastPassing_bounds hlh F).1
    · have ht' : t ∈ Ioc l h := mem_Ioc.mpr
        ⟨lt_of_le_of_ne (mem_Icc.mp ht).1 (Ne.symm he),(mem_Icc.mp ht).2⟩
      rw [or_iff_right he]
      exact (lastPassing_survival F ht' hF).symm
  constructor
  · intro h
    let i := min x (z-lo₂)
    let j := z-i
    have hi : i ∈ Icc lo₁ hi₁ := mem_Icc.mpr
      ⟨le_min hx.1 (by omega),(min_le_left ..).trans hx.2⟩
    have hj : j ∈ Icc lo₂ hi₂ := mem_Icc.mpr
      ⟨by dsimp [j,i]; omega,by dsimp [j,i]; omega⟩
    exact ⟨i,hi,j,hj,by dsimp [j]; omega,
      (pass_iff hlo₁ i hi hp).mpr (min_le_left ..),
      (pass_iff hlo₂ j hj hq).mpr (by dsimp [j,i]; omega)⟩
  · rintro ⟨i,hi,j,hj,hij,hi',hj'⟩
    have hix := (pass_iff hlo₁ i hi hp).mp hi'
    have hjy := (pass_iff hlo₂ j hj hq).mp hj'
    omega

omit [DecidableEq α] in
/-- The aggregate trial reads the first test in decreasing order,
while the test of its complementary row increases with the split
rank. Its greedy choice detects exactly the existence of a passing split. -/
theorem greedy_trial_iff_passing_split (lo hi : ℤ) (hlo : lo ≤ hi)
    (P Q : ℤ → Prop)
    (hp : ∀ i j, lo < i → i ≤ j → j ≤ hi → P j → P i)
    (hq : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → Q i → Q j) :
    Q (lastPassing lo hi P) ↔ ∃ i ∈ Icc lo hi, (i = lo ∨ P i) ∧ Q i := by
  let t := lastPassing lo hi P
  have ht := lastPassing_bounds hlo P
  change Q t ↔ _
  constructor
  · intro h
    have hP : t = lo ∨ P t := by
      by_cases ht₀ : t = lo
      · exact Or.inl ht₀
      · refine Or.inr ((lastPassing_survival P (z := t) ?_ hp).mp le_rfl)
        exact mem_Ioc.mpr ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),ht.2⟩
    exact ⟨t,mem_Icc.mpr ht,hP,h⟩
  · rintro ⟨i,hi,hP,hQ⟩
    refine hq i t (mem_Icc.mp hi).1 ?_ ht.2 hQ
    rcases hP with he | hpass
    · exact he ▸ ht.1
    · by_cases he : i = lo
      · exact he ▸ ht.1
      · apply (lastPassing_survival P (z := i) ?_ hp).mpr hpass
        exact mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hi).1 (Ne.symm he),(mem_Icc.mp hi).2⟩

/-- Use a sentinel strictly below the feasible split interval. This
represents failure at every feasible split without forcing the lowest
feasible split to pass. -/
theorem greedy_trial_sentinel_iff (lo hi : ℤ) (hlo : lo ≤ hi) (P Q : ℤ → Prop)
    (hn : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → Q i → Q j) :
    (lo ≤ lastPassing (lo-1) hi P ∧ Q (lastPassing (lo-1) hi P)) ↔
      ∃ i ∈ Icc lo hi, P i ∧ Q i := by
  classical
  let c := lastPassing (lo-1) hi P
  have hc := lastPassing_bounds (by omega : lo-1 ≤ hi) P
  have hp (z : ℤ) (hz : z ∈ Ioc (lo-1) hi) (h : P z) : z ≤ c := by
    unfold c lastPassing
    apply le_max'
    exact mem_insert_of_mem (mem_filter.mpr ⟨hz,h⟩)
  change (lo ≤ c ∧ Q c) ↔ _
  constructor
  · intro h
    have hmem : c ∈ insert (lo-1) ((Ioc (lo-1) hi).filter P) := max'_mem ..
    have hP := (mem_filter.mp ((mem_insert.mp hmem).resolve_left (by omega))).2
    exact ⟨c,mem_Icc.mpr ⟨h.1,hc.2⟩,hP,h.2⟩
  · rintro ⟨i,hi,hP,hQ⟩
    have hli := (mem_Icc.mp hi).1
    have hic := hp i (mem_Ioc.mpr ⟨by omega,(mem_Icc.mp hi).2⟩) hP
    exact ⟨hli.trans hic,hn i c hli hic hc.2 hQ⟩

end WindowTree
