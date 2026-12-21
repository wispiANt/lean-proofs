module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Coverage by consecutive slices, or by checking all residual trees at once. -/
namespace TreeSwitchZero.Enumeration
open CensusCheck Shape

theorem wholeBand {m : ℕ} (tested : verify22 m = true) : safeBand m 0 m := by
  intro a b ha hb hn _ hh hp
  have mem : b ∈ generate (22-m) (22-m) m := by
    rw [← hn]
    exact mem_generate hb le_rfl hh
  exact join_ok tested ha mem (score_dvd 22 _ hp 17 8 (by unfold Classification.Needed; decide))

theorem coverBands (tested : ∀ m, 5 ≤ m → m ≤ 11 → safeBand m 0 m) :
    ∀ t ∈ shapes 22, selected 22 t = true → Passes 22 (model t) →
      Classified representatives (model t) := by
  intro t ht hs hp
  have low := largest_gt_four ht hp
  obtain ⟨size,sorted,high⟩ := generate_spec (List.mem_filter.mp ht).1
  cases t with
  | tip => exact (show ¬ (4 < largest tip) by decide) low |>.elim
  | fork a b =>
    change order a + order b = 22 at size
    change 4 < order a at low
    change order a ≤ 11 at high
    have ha := mem_generate sorted.1 le_rfl (largest_le a).le
    have bound : largest b ≤ order a := (Prod.Lex.toLex_le_toLex'.mp sorted.2.2).1
    have h := tested _ low high ha sorted.2.1 (by omega) (Nat.zero_le _) bound hp
    exact explain_sound valid22 (by simpa [certify22,hs] using h)

end TreeSwitchZero.Enumeration
