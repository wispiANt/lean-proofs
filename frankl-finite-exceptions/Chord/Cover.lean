module

public import Chord.Tile

@[expose] public section

/-! Closed covers, including irregular subdivisions. Peel off a tile
containing the lower left corner. The remainder lies on the right or
above the tile. No enumeration of the cross product of breakpoints. -/

open Set
namespace Chord.AnalyticKernel.Tile

def covers : List Tile → ℚ → ℚ → ℚ → ℚ → Bool
  | [], _, _, _, _ => false
  | t :: ts, a, b, c, d =>
    if t.a₀ ≤ a ∧ a < t.a₁ ∧ t.m₀ ≤ c ∧ c < t.m₁ then
      (decide (b ≤ t.a₁) || covers ts t.a₁ b c d) &&
      (decide (d ≤ t.m₁) || covers ts a (min b t.a₁) t.m₁ d)
    else covers ts a b c d

def Inside (t : Tile) (x y : ℝ) : Prop :=
  x ∈ Icc (t.a₀ : ℝ) (t.a₁ : ℝ) ∧ y ∈ Icc (t.m₀ : ℝ) (t.m₁ : ℝ)

theorem locate {ts : List Tile} {a b c d : ℚ} {x y : ℝ}
    (h : covers ts a b c d = true)
    (hx : x ∈ Icc (a : ℝ) (b : ℝ)) (hy : y ∈ Icc (c : ℝ) (d : ℝ)) :
    ∃ t ∈ ts, t.Inside x y := by
  induction ts generalizing a b c d with
  | nil => contradiction
  | cons t ts ih =>
    rw [covers] at h
    suffices t.Inside x y ∨ (∃ u ∈ ts, u.Inside x y) by
      rcases this with h | ⟨u,hu,h⟩
      · exact ⟨t,List.mem_cons_self,h⟩
      · exact ⟨u,List.mem_cons_of_mem _ hu,h⟩
    split at h
    · rename_i hcorner
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      by_cases hr : x ≤ (t.a₁ : ℝ)
      · by_cases hu : y ≤ (t.m₁ : ℝ)
        · exact .inl ⟨⟨(Rat.cast_le.mpr hcorner.1).trans hx.1,hr⟩,
            ⟨(Rat.cast_le.mpr hcorner.2.2.1).trans hy.1,hu⟩⟩
        have hn : ¬d ≤ t.m₁ := fun hd => hu (hy.2.trans (Rat.cast_le.mpr hd))
        exact .inr (ih (h.2.resolve_left hn)
          ⟨hx.1,by rw [Rat.cast_min]; exact le_min hx.2 hr⟩ ⟨le_of_not_ge hu,hy.2⟩)
      have hn : ¬b ≤ t.a₁ := fun hb => hr (hx.2.trans (Rat.cast_le.mpr hb))
      exact .inr (ih (h.1.resolve_left hn) ⟨le_of_not_ge hr,hx.2⟩ hy)
    · exact .inr (ih h hx hy)

theorem on_union {ts : List Tile} {check : Tile → Bool} {x y : ℝ} {P : Prop}
    (sound : ∀ t, check t = true → t.Inside x y → P)
    (ok : ts.all check = true) (mem : ∃ t ∈ ts, t.Inside x y) : P := by
  obtain ⟨t,ht,h⟩ := mem
  exact sound t (List.all_eq_true.mp ok t ht) h

def both (f : Bool → Bool) := f false && f true

theorem both_true {f : Bool → Bool} (h : both f = true) (i : Bool) : f i = true := by
  cases i
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

end Chord.AnalyticKernel.Tile
