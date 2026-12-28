module

public import Joined.SplitQuantileInterface

@[expose] public section

/-! Feasibility of every selected child count, including count zero. -/

open Finset

namespace Diffuse

theorem splitQuantile_has_witness {l h s y : ℕ} {z : ℝ}
    (hy : splitQuantile l h s y z) :
    ∃ X ∈ slice l h, countPrefix X s = y := by
  by_contra! hnone
  have he : ((slice l h).filter fun X => (countPrefix X s : ℤ) ≤ (y : ℤ) - 1) =
      (slice l h).filter fun X => (countPrefix X s : ℤ) ≤ y := by
    ext X
    simp only [mem_filter]
    constructor
    · rintro ⟨hX,hc⟩
      exact ⟨hX, by linarith⟩
    · rintro ⟨hX,hc⟩
      have hn := hnone X hX
      exact ⟨hX, by omega⟩
  obtain ⟨hl,hu⟩ := hy
  unfold splitCDF at hl hu
  rw [he] at hl
  exact (not_lt_of_ge hu) hl

private theorem card_prefix_le {l : ℕ} (X : Finset (Fin l)) (s : ℕ) :
    countPrefix X s ≤ s := by
  let f (i : (X.filter fun i => i.val < s)) : Fin s :=
    ⟨i.1.val, (mem_filter.mp i.2).2⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    have hh := congrArg (Fin.val : Fin s → ℕ) h
    exact hh
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  exact hc

private theorem card_suffix_le {l : ℕ} (X : Finset (Fin l)) (s : ℕ) (hs : s ≤ l) :
    (X.filter fun i => ¬ i.val < s).card ≤ l-s := by
  let f (i : (X.filter fun i => ¬ i.val < s)) : Fin (l-s) :=
    ⟨i.1.val-s, by
      have h := (mem_filter.mp i.2).2
      have hi := i.1.isLt
      omega⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    have hl := (mem_filter.mp i.2).2
    have hr := (mem_filter.mp j.2).2
    have he := congrArg Fin.val h
    change i.1.val - s = j.1.val - s at he
    omega
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  exact hc

/-- The quantile always selects a feasible pair of child counts. -/
theorem splitQuantile_child_support {l h s y : ℕ} {z : ℝ} (hs : s ≤ l)
    (hy : splitQuantile l h s y z) : y ≤ s ∧ y ≤ h ∧ h-y ≤ l-s := by
  obtain ⟨X,hX,hcount⟩ := splitQuantile_has_witness hy
  have hXh : X.card = h := (mem_powersetCard.mp hX).2
  have hsplit := card_filter_add_card_filter_not (s := X) (fun i => i.val < s)
  change countPrefix X s + (X.filter fun i => ¬ i.val < s).card = X.card at hsplit
  rw [hcount,hXh] at hsplit
  have hR := card_suffix_le X s hs
  exact ⟨hcount ▸ card_prefix_le X s, by omega, by omega⟩

end Diffuse
