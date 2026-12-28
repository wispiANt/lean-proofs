module

public import UnequalIncidence

@[expose] public section

/- Adapted from Allocation.lean. -/

open Finset
noncomputable section
namespace AllColours
open TwoColours Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

def premium (C : Clock r) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (H : Prices) (S : Finset V) (t : V → ℝ)
    (J : Finset (Slots r U)) (i : Slots r U) :=
  if i ∈ lifted r U S ∧ lifted r U S ⊆ J then
    C.term (division H (S ∩ U).card J.card) w π S (forced π U L t J.toLeft)
  else 0

def basic (C : Clock r) (T : Family V) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (E : Costs) (S : Finset V) (t : V → ℝ)
    (J : Finset (Slots r U)) (i : Slots r U) :=
  Sum.elim (fun a => C.portion T w π U L J.toLeft a (E J.card) S t) (fun _ => 0) i

lemma allocation (C : Clock r) (T : Family V) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (E : Costs) (H : Prices) (S : Finset V) (t : V → ℝ)
    {J : Finset (Slots r U)} (hj : J ⊆ pad r U) {i : Slots r U} (hi : i ∈ pad r U \ J) :
    incidence C T w π U L E H S J i t =
      premium C w π U L H S t (insert i J) i + basic C T w π U L E S t J i := by
  cases i with
  | inr i => simp [incidence,premium,basic,lifted]
  | inl i =>
    unfold incidence premium basic
    simp only [Sum.elim_inl,toLeft_insert_inl,Clock.paired]
    split
    · exact add_comm _ _
    next hc =>
      rw [zero_add]
      unfold Clock.portion
      dsimp only
      split
      · let b := threshold π t i J.toLeft (outsideOrder U L t)
        let P := before π t J.toLeft b (outsideOrder U L t)
        have hn : ¬ (S ⊆ insert i P ∧ ¬ S ⊆ P) := by
          intro h
          apply hc
          have hi' : i ∈ U \ J.toLeft := by simpa [pad] using hi
          have he : forced π U L t J.toLeft ∩ U = J.toLeft :=
            forced_inter π U L t (subset_disjSum.mp hj).1
          have hp : P ⊆ forced π U L t J.toLeft := before_sub _ _ _ _ _
          have hS : i ∈ S := by
            by_contra h'
            exact h.2 fun _ ha => (mem_insert.mp (h.1 ha)).resolve_left (by grind)
          refine ⟨by simpa [lifted] using
            (mem_inter.mpr ⟨hS,(mem_sdiff.mp hi').1⟩ : i ∈ S ∩ U),?_⟩
          rw [lifted,disjSum_subset,toLeft_insert_inl]
          refine ⟨?_,empty_subset _⟩
          intro a ha
          obtain ⟨haS,haU⟩ := mem_inter.mp ha
          rcases mem_insert.mp (h.1 haS) with h'|h'
          · exact mem_insert.mpr (.inl h')
          · exact mem_insert.mpr (.inr (he ▸ mem_inter.mpr ⟨hp h',haU⟩))
        rw [Clock.share,ite_eq_right hn,mul_zero]
      · rfl

lemma premium_sum (C : Clock r) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (H : Prices) (S : Finset V) (t : V → ℝ)
    {J : Finset (Slots r U)} (hj : J ⊆ pad r U) :
    let Q := forced π U L t J.toLeft
    let p := π Q
    ∑ i ∈ J, premium C w π U L H S t J i =
      H J.card p * (if Disjoint S U then 0 else mass r w Q p (C.h p) (C.τ p) S) := by
  intro Q p
  have he : Q ∩ U = J.toLeft := forced_inter π U L t (subset_disjSum.mp hj).1
  by_cases hd : Disjoint S U
  · simp [premium,lifted,hd,disjoint_iff_inter_eq_empty.mp hd]
  rw [ite_eq_right hd]
  by_cases ha : lifted r U S ⊆ J
  · obtain ⟨i,hi,hj'⟩ := not_disjoint_iff.mp hd
    have hn : (0:ℝ) < (S ∩ U).card := by
      exact_mod_cast (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj'⟩⟩ : 0 < (S ∩ U).card)
    simp only [premium,ha,and_true]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,sum_const,lifted_card,nsmul_eq_mul]
    unfold Clock.term division
    dsimp only [Q,p]
    field_simp
  · have hS : ¬ S ⊆ Q := fun h => ha (disjSum_subset.mpr
      ⟨he ▸ inter_subset_inter h Subset.rfl,empty_subset _⟩)
    simp [premium,ha,mass,hS]


def thresholdCost (π : Finset V → ℝ) (U : Finset V) (L : List V)
    (E : Costs) (t : V → ℝ) (J : Finset (Slots r U)) (i : Slots r U) :=
  Sum.elim (fun a => E J.card (threshold π t a J.toLeft (outsideOrder U L t))
    (π (forced π U L t J.toLeft))) (fun _ => 0) i

lemma basic_sum (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (U : Finset V) (L : List V) (E : Costs) (t : V → ℝ)
    {J : Finset (Slots r U)} (hj : J ⊆ pad r U) {i : Slots r U} (hi : i ∈ pad r U \ J)
    (hE : Clock.Regular (E J.card)) :
    ∑ S ∈ T, basic C T w π U L E S t J i = thresholdCost π U L E t J i := by
  cases i with
  | inr i => simp [basic,thresholdCost]
  | inl i =>
    let Q := forced π U L t J.toLeft
    let p := π Q
    let b := threshold π t i J.toLeft (outsideOrder U L t)
    let P := before π t J.toLeft b (outsideOrder U L t)
    have hi' : i ∈ U \ J.toLeft := by simpa [pad] using hi
    have he : Q ∩ U = J.toLeft := forced_inter π U L t (subset_disjSum.mp hj).1
    have hn : i ∉ Q := fun h => (mem_sdiff.mp hi').2 (he ▸ mem_inter.mpr ⟨h,(mem_sdiff.mp hi').1⟩)
    have hle : b ≤ p := threshold_le_root (hπ.anti hw) (schedule_ordered _ _) _ _
    change (∑ S ∈ T, if b < p then E J.card b p * C.share T w i P b S else 0) = E J.card b p
    rcases hle.eq_or_lt with h|h
    · simp [h,p,(hE _ (hπ Q).1).2.2]
    · have hl : 0 < C.link T w i P b := hπ.link_pos hw i _ hn h
      simp only [ite_eq_left h,← mul_sum,Clock.share_total hl,mul_one]

theorem accounts_eq (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {U : Finset V} (hu : U.card < r) (L : List V) (E : Costs) (H : Prices)
    (hr : ∀ j < r-1, Clock.Regular (E j)) (t : V → ℝ) :
    let Q := fun J : Finset (Slots r U) => forced π U L t J.toLeft
    let p := fun J => π (Q J)
    ∑ S ∈ T, account C T w π U L E H S t =
      (∑ J ∈ (pad r U).powerset, H J.card (p J) *
        overlap r T w (Q J) (p J) (C.h (p J)) (C.τ (p J)) U) +
      ∑ J ∈ (pad r U).powerset, ∑ i ∈ pad r U \ J, thresholdCost π U L E t J i := by
  intro Q p
  have he (S) : account C T w π U L E H S t =
      (∑ J ∈ (pad r U).powerset, ∑ i ∈ J, premium C w π U L H S t J i) +
      ∑ J ∈ (pad r U).powerset, ∑ i ∈ pad r U \ J, basic C T w π U L E S t J i := by
    rw [adjacent,← sum_add_distrib]
    refine sum_congr rfl fun J hj => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => allocation C T w π U L E H S t (mem_powerset.mp hj) hi
  simp_rw [he]
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun J hj => ?_
    unfold overlap
    rw [mul_sum]
    exact sum_congr rfl fun S _ => premium_sum C w π U L H S t (mem_powerset.mp hj)
  · rw [sum_comm]
    refine sum_congr rfl fun J hj => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi => basic_sum hπ hw U L E t (mem_powerset.mp hj) hi (hr _ ?_)
    have hk := card_le_card (insert_subset (mem_sdiff.mp hi).1 (mem_powerset.mp hj))
    rwa [pad_card hu,card_insert_of_notMem (mem_sdiff.mp hi).2] at hk

end AllColours
