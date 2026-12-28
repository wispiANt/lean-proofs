module

public import Joined.Full.NodeDensity
public import Joined.Full.RowLaw

@[expose] public section

/-! The number of marked repeats of one row. -/

open Finset Window WindowMerge LastTools WindowTree
open scoped BigOperators

namespace WindowFull

theorem recipient_marks {N slots marks rows : ℕ} (label : Fin slots ↪ Fin N) (h : marks ≤ slots)
    (i : Fin rows) :
    (designatedMarkedSlots label marks ∩ cyclicRecipientLabels label i).card ≤ marks / rows + 1 := by
  refine le_trans (card_le_card ?_)
    (cyclic_recipient_label_card ((Fin.castLEEmb h).trans label) i)
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hx
  unfold designatedMarkedSlots at h₁
  unfold cyclicRecipientLabels at h₂ ⊢
  obtain ⟨j, hj, rfl⟩ := mem_map.mp h₁
  obtain ⟨j', hj', he⟩ := mem_map.mp h₂
  have he' := label.injective he
  subst he'
  exact mem_map.mpr ⟨⟨j'.val, (mem_filter.mp hj).2⟩,
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2⟩, rfl⟩

theorem single_marks_le {N slots marks r : ℕ} (label : Fin slots ↪ Fin N) (h : marks ≤ slots)
    {t s : MergeShape} (hr : t.rows + s.rows = r) (ht : 5 * t.rows ≤ 3 * r)
    (hs : 5 * s.rows ≤ 3 * r) (hr₀ : 0 < r) (j : ℕ) :
    ((designatedMarkedSlots label marks ∩ designatedForestSingle label t s j).card : ℝ) ≤
      3 * ((marks : ℝ) + r) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr₀
  have key {rows : ℕ} (hrows : r ≤ 3 * rows) (i : Fin rows) :
      ((designatedMarkedSlots label marks ∩ cyclicRecipientLabels label i).card : ℝ) ≤
        3 * ((marks : ℝ) + r) / r := by
    have h₁ : ((designatedMarkedSlots label marks ∩ cyclicRecipientLabels label i).card : ℝ) ≤
        (marks / rows : ℕ) + 1 := by exact_mod_cast recipient_marks label h i
    have hR : (r : ℝ) ≤ 3 * rows := by exact_mod_cast hrows
    have hrow₀ : (0 : ℝ) < rows := by linarith
    have h₂ : ((marks / rows : ℕ) : ℝ) ≤ 3 * marks / r :=
      Nat.cast_div_le.trans (by
        rw [div_le_div_iff₀ hrow₀ hr']
        nlinarith [(Nat.cast_nonneg marks : (0 : ℝ) ≤ marks)])
    have h₃ : 3 * ((marks : ℝ) + r) / r = 3 * marks / r + 3 := by field_simp
    linarith
  unfold designatedForestSingle
  split_ifs
  · exact key (by omega) _
  · exact key (by omega) _
  · rw [inter_empty, card_empty, Nat.cast_zero]; positivity

theorem single_card_le {N slots r : ℕ} (label : Fin slots ↪ Fin N)
    {t s : MergeShape} (hr : t.rows + s.rows = r) (ht : 5 * t.rows ≤ 3 * r)
    (hs : 5 * s.rows ≤ 3 * r) (hr₀ : 0 < r) (j : ℕ) :
    ((designatedForestSingle label t s j).card : ℝ) ≤ 3 * ((slots : ℝ) + r) / r := by
  have h := single_marks_le label le_rfl hr ht hs hr₀ j
  have e : designatedMarkedSlots label slots = univ.map label := by
    unfold designatedMarkedSlots
    rw [filter_true_of_mem fun j _ => j.isLt]
  rwa [e, inter_eq_right.mpr (single_subset label t s j)] at h

end WindowFull
