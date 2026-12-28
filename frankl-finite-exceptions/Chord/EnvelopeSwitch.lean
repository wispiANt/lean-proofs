module

public import Chord.PersistenceInterval
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Locate the last crossing to the left and the first crossing to the right
of strictly ordered continuous envelopes. -/

open Set

namespace Chord

theorem last_envelope_tie {a x : ℝ} {C S : ℝ → ℝ} (hax : a < x)
    (hC : ContinuousOn C (Icc a x)) (hS : ContinuousOn S (Icc a x))
    (ha : C a < S a) (hx : S x < C x) :
    ∃ r ∈ Ioo a x, C r = S r ∧ ∀ t ∈ Ioc r x, S t < C t := by
  let T := {r ∈ Icc a x | C r ≤ S r}
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hC hS)
    (fun _ ht => ht.1)
  obtain ⟨r,hr,hm⟩ := hT.exists_isMaxOn ⟨a,⟨le_rfl,hax.le⟩,ha.le⟩ continuous_id.continuousOn
  have hrx : r < x := hr.1.2.lt_of_ne (fun h => hx.not_ge (h ▸ hr.2))
  have hc : C r = S r := by
    by_contra he
    have hr' : C r < S r := hr.2.lt_of_ne he
    obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hrx.le
      ((hC.sub hS).mono (Icc_subset_Icc_left hr.1.1))
      (show (0 : ℝ) ∈ Icc (C r-S r) (C x-S x) from ⟨(sub_neg.mpr hr').le,(sub_pos.mpr hx).le⟩)
    have htT : t ∈ T := ⟨⟨hr.1.1.trans ht.1,ht.2⟩,sub_nonpos.mp hzero.le⟩
    have htr : t = r := le_antisymm (hm htT) ht.1
    exact (sub_neg.mpr hr').ne (htr ▸ hzero)
  refine ⟨r,⟨hr.1.1.lt_of_ne ?_,hrx⟩,hc,?_⟩
  · intro h
    exact ha.ne (h ▸ hc)
  · intro t ht
    by_contra! hh
    exact ht.1.not_ge (hm ⟨⟨hr.1.1.trans ht.1.le,ht.2⟩,hh⟩)

theorem next_envelope_tie_or_end {x z : ℝ} {C S : ℝ → ℝ} (hxz : x < z)
    (hC : ContinuousOn C (Icc x z)) (hS : ContinuousOn S (Icc x z))
    (hx : C x < S x) :
    ∃ r ∈ Ioc x z, C r ≤ S r ∧ (r = z ∨ C r = S r) ∧
      ∀ t ∈ Ico x r, C t < S t := by
  let T := {r ∈ Icc x z | S r ≤ C r}
  by_cases hne : T.Nonempty
  · have hT : IsCompact T := isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hS hC)
      (fun _ ht => ht.1)
    obtain ⟨r,hr,hm⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
    have hxr : x < r := hr.1.1.lt_of_ne (fun h => hx.not_ge (h.symm ▸ hr.2))
    have hc : C r = S r := by
      by_contra he
      have hr' : S r < C r := hr.2.lt_of_ne (Ne.symm he)
      obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hxr.le
        ((hC.sub hS).mono (Icc_subset_Icc_right hr.1.2))
        (show (0 : ℝ) ∈ Icc (C x-S x) (C r-S r) from ⟨(sub_neg.mpr hx).le,(sub_pos.mpr hr').le⟩)
      have htT : t ∈ T := ⟨⟨ht.1,ht.2.trans hr.1.2⟩,sub_nonneg.mp hzero.ge⟩
      have htr : t = r := le_antisymm ht.2 (hm htT)
      exact (sub_pos.mpr hr').ne' (htr ▸ hzero)
    refine ⟨r,⟨hxr,hr.1.2⟩,hc.le,Or.inr hc,?_⟩
    intro t ht
    by_contra! hh
    exact ht.2.not_ge (hm ⟨⟨ht.1,ht.2.le.trans hr.1.2⟩,hh⟩)
  · have hh (t : ℝ) (ht : t ∈ Icc x z) : C t < S t := by
      by_contra! hh
      exact hne ⟨t,ht,hh⟩
    exact ⟨z,⟨hxz,le_rfl⟩,(hh z ⟨hxz.le,le_rfl⟩).le,Or.inl rfl,
      fun t ht => hh t (Ico_subset_Icc_self ht)⟩

end Chord
