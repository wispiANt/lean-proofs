module

public import FranklWangUniform.Tail
public import FranklWangUniform.Summation

@[expose] public section

namespace FranklWangUniform

open Finset

variable {p : EndpointParameters} (T : TailData p)

private theorem single_section_le :
    ((T.H.filter (T.first ∉ ·)).filter (T.second ∈ ·)).card ≤ T.single.card := by
  apply card_le_card_of_injOn (fun A => A.erase T.second)
  · intro A h
    obtain ⟨ha, hsecond⟩ := mem_filter.mp h
    obtain ⟨hH, hfirst⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      exact T.mem_tail.mpr ⟨fun he => hfirst (he ▸ hi), hne⟩
    · rw [card_erase_of_mem hsecond, mem_layer.mp (T.uniform hH)]
    · simpa only [insert_erase hsecond] using hH
  · intro A hA B hB he
    have hA' := (mem_filter.mp hA).2
    have hB' := (mem_filter.mp hB).2
    simpa only [insert_erase hA', insert_erase hB'] using congrArg (insert T.second) he

private theorem first_section_le :
    ((T.H.filter (T.first ∈ ·)).filter (T.second ∉ ·)).card ≤ T.single.card := by
  apply card_le_card_of_injOn (fun A => A.erase T.first)
  · intro A h
    obtain ⟨ha, hsecond⟩ := mem_filter.mp h
    obtain ⟨hH, hfirst⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
      T.shifted A hH T.first T.second T.first_lt_second hfirst hsecond⟩
    · intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      exact T.mem_tail.mpr ⟨hne, fun he => hsecond (he ▸ hi)⟩
    · rw [card_erase_of_mem hfirst, mem_layer.mp (T.uniform hH)]
  · intro A hA B hB he
    have hA' := (mem_filter.mp (mem_filter.mp hA).1).2
    have hB' := (mem_filter.mp (mem_filter.mp hB).1).2
    simpa only [insert_erase hA', insert_erase hB'] using congrArg (insert T.first) he

private theorem double_section_le :
    ((T.H.filter (T.first ∈ ·)).filter (T.second ∈ ·)).card ≤ T.double.card := by
  apply card_le_card_of_injOn (fun A => (A.erase T.first).erase T.second)
  · intro A h
    obtain ⟨ha, hsecond⟩ := mem_filter.mp h
    obtain ⟨hH, hfirst⟩ := mem_filter.mp ha
    have hsecond' := mem_erase.mpr ⟨T.first_ne_second.symm, hsecond⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨hsecond, hi⟩ := mem_erase.mp hi
      exact T.mem_tail.mpr ⟨(mem_erase.mp hi).1, hsecond⟩
    · rw [card_erase_of_mem hsecond', card_erase_of_mem hfirst, mem_layer.mp (T.uniform hH)]
      omega
    · simpa only [insert_erase hsecond', insert_erase hfirst] using hH
  · intro A hA B hB he
    have hAf := (mem_filter.mp (mem_filter.mp hA).1).2
    have hBf := (mem_filter.mp (mem_filter.mp hB).1).2
    have hAs := mem_erase.mpr ⟨T.first_ne_second.symm, (mem_filter.mp hA).2⟩
    have hBs := mem_erase.mpr ⟨T.first_ne_second.symm, (mem_filter.mp hB).2⟩
    simpa only [insert_erase hAs, insert_erase hBs, insert_erase hAf, insert_erase hBf] using
      congrArg (fun C => insert T.first (insert T.second C)) he

theorem sectionBudget : SectionBudget := by
  intro p T
  have hpure :
      (T.H.filter (T.first ∉ ·)).filter (T.second ∉ ·) = T.H ∩ T.tail.powersetCard p.d := by
    ext A
    simp only [mem_filter, mem_inter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hA, hf⟩, hs⟩
      exact ⟨hA, fun i hi => T.mem_tail.mpr ⟨fun e => hf (e ▸ hi), fun e => hs (e ▸ hi)⟩,
        mem_layer.mp (T.uniform hA)⟩
    · rintro ⟨hA, hT, _⟩
      exact ⟨⟨hA, fun h => (T.mem_tail.mp (hT h)).1 rfl⟩,
        fun h => (T.mem_tail.mp (hT h)).2 rfl⟩
  have hf := card_filter_add_card_filter_not (s := T.H) (p := (T.first ∈ ·))
  have hs₁ := card_filter_add_card_filter_not (s := T.H.filter (T.first ∈ ·)) (p := (T.second ∈ ·))
  have hs₂ := card_filter_add_card_filter_not (s := T.H.filter (T.first ∉ ·)) (p := (T.second ∈ ·))
  rw [hpure] at hs₂
  have h₁ := single_section_le T
  have h₂ := first_section_le T
  have h₃ := double_section_le T
  have h₄ := T.pure_card
  exact_mod_cast (show T.H.card + (T.forbidden p.d).card ≤
    (p.n - 2).choose p.d + 2 * T.single.card + T.double.card by omega)

end FranklWangUniform
