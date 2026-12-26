module

public import FranklWangUniform.Tail
public import FranklWangUniform.Summation

@[expose] public section

namespace FranklWangUniform

open Finset

noncomputable section

variable {p : EndpointParameters} (T : TailData p)

private theorem extensions_eq_image {c : Finset (Fin p.n)} (hc : c ∈ T.double) :
    T.single.filter (c ⊆ ·) = (T.tail \ c).image fun v => insert v c := by
  ext x
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hx, hcx⟩
    obtain ⟨hxt, hxd⟩ := mem_powersetCard.mp (mem_filter.mp hx).1
    have hcd := (mem_powersetCard.mp (mem_filter.mp hc).1).2
    have hdiff : (x \ c).card = 1 := by
      rw [card_sdiff_of_subset hcx, hxd, hcd]
      have := p.two_le_d
      omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hdiff
    have hvcx : v ∈ x \ c := by simp [hv]
    obtain ⟨hvx, hvc⟩ := mem_sdiff.mp hvcx
    refine ⟨v, mem_sdiff.mpr ⟨hxt hvx, hvc⟩, ?_⟩
    rw [← singleton_union, ← hv, sdiff_union_of_subset hcx]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨T.double_extension_single hc hv, subset_insert _ _⟩

private theorem extension_sum {c : Finset (Fin p.n)} (hc : c ∈ T.double) :
    (∑ v ∈ T.tail \ c, (T.phi ((T.tail \ c).erase v) - 2 * p.d / (p.q : ℚ))) =
      ∑ x ∈ T.single.filter (c ⊆ ·), T.surplus x := by
  rw [extensions_eq_image T hc, sum_image]
  · apply sum_congr rfl
    intro v _
    have he : (T.tail \ c).erase v = T.tail \ insert v c := by
      ext i
      simp only [mem_erase, mem_sdiff, mem_insert]
      tauto
    simp only [TailData.surplus, he]
  · intro u hu v hv heq
    have hu' := (mem_sdiff.mp hu).2
    have h := mem_insert_self u c
    change insert u c = insert v c at heq
    rw [heq, mem_insert] at h
    exact h.resolve_right hu'

private theorem contained_double_card {x : Finset (Fin p.n)} (hx : x ∈ T.single) :
    (T.double.filter (· ⊆ x)).card ≤ p.d - 1 := by
  have h := (mem_powersetCard.mp (mem_filter.mp hx).1).2
  have hsub : T.double.filter (· ⊆ x) ⊆ x.powersetCard (p.d - 2) := by
    intro c hc
    have hh := mem_filter.mp hc
    exact mem_powersetCard.mpr ⟨hh.2, (mem_powersetCard.mp (mem_filter.mp hh.1).1).2⟩
  refine (card_le_card hsub).trans_eq ?_
  rw [card_powersetCard, h]
  have hd := p.two_le_d
  have he : p.d - 2 = p.d - 1 - 1 := by omega
  rw [he, Nat.choose_symm (by omega : 1 ≤ p.d - 1), Nat.choose_one_right]

private theorem sum_extension_le (hσ : ∀ x ∈ T.single, 0 ≤ T.surplus x) :
    (∑ c ∈ T.double, ∑ x ∈ T.single.filter (c ⊆ ·), T.surplus x) ≤
      (p.d - 1 : ℕ) * ∑ x ∈ T.single, T.surplus x := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast contained_double_card T hx) (hσ x hx)

/-- The strict part of the surplus summation. -/
theorem summed_surplus_strict_of_nonneg (hσ : ∀ x ∈ T.single, 0 ≤ T.surplus x)
    (doubleBound : DoubleSectionSurplus) (hne : T.double.Nonempty) :
    (p.d : ℚ) / p.q * T.double.card < ∑ x ∈ T.single, T.surplus x := by
  have hd : (0 : ℚ) < (p.d - 1 : ℕ) := by
    exact_mod_cast (by have := p.two_le_d; omega : 0 < p.d - 1)
  have hsum : (∑ _c ∈ T.double, (p.d : ℚ) * (p.d - 1 : ℕ) / p.q) <
      ∑ c ∈ T.double, ∑ x ∈ T.single.filter (c ⊆ ·), T.surplus x :=
    sum_lt_sum_of_nonempty hne fun c hc => (doubleBound T c hc).trans_eq (extension_sum T hc)
  rw [sum_const, nsmul_eq_mul] at hsum
  apply (mul_lt_mul_iff_right₀ hd).mp
  calc
    _ = (T.double.card : ℚ) * ((p.d : ℚ) * (p.d - 1 : ℕ) / p.q) := by ring
    _ < _ := hsum.trans_le (sum_extension_le T hσ)

theorem summed_surplus_strict (localBound : LocalScoreBound)
    (doubleBound : DoubleSectionSurplus) (hne : T.double.Nonempty) :
    (p.d : ℚ) / p.q * T.double.card < ∑ x ∈ T.single, T.surplus x :=
  summed_surplus_strict_of_nonneg T
    (fun _ hx => sub_nonneg.mpr (T.active_surplus_nonneg localBound hx)) doubleBound hne

def PointwiseSurplus : Prop :=
  ∀ {p} (T : TailData p), ∀ x ∈ T.single, 0 ≤ T.surplus x

theorem summed_surplus_of_nonneg (pointwise : PointwiseSurplus)
    (doubleBound : DoubleSectionSurplus) : SummedSurplus := by
  intro p T
  by_cases h : T.double.Nonempty
  · exact (summed_surplus_strict_of_nonneg T (pointwise T) doubleBound h).le
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero]
    exact sum_nonneg (pointwise T)

theorem summed_surplus_of_local (localBound : LocalScoreBound)
    (doubleBound : DoubleSectionSurplus) : SummedSurplus :=
  summed_surplus_of_nonneg
    (fun T _ hx => sub_nonneg.mpr (T.active_surplus_nonneg localBound hx)) doubleBound

end

end FranklWangUniform
