module

public import FW.Cells
public import FW.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Interpretation of the integer power tests and coverage of the split trees. -/
namespace FW.Cells

theorem power_bounds {k t : ℕ} {e : Exp} (hb : 0 < e.b) (h : power k e t = true) :
    (t : ℝ) / S ≤ ((k : ℝ) / S) ^ ((e.a : ℝ) / e.b) ∧
    ((k : ℝ) / S) ^ ((e.a : ℝ) / e.b) < ((t : ℝ)+1) / S := by
  simp only [power, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : (0 : ℝ) < S := by unfold S; norm_num
  have hd : (0 : ℝ) < e.b := by exact_mod_cast hb
  have he : (((k : ℝ) / S) ^ ((e.a : ℝ) / e.b)) ^ e.b = ((k : ℝ) / S) ^ e.a := by
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hd.ne', Real.rpow_natCast]
  constructor
  · by_contra! hlt
    have ht := pow_lt_pow_left₀ hlt (by positivity) hb.ne'
    rw [he, div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at ht
    exact (not_lt_of_ge h.1) (by exact_mod_cast ht)
  · by_contra! hle
    have ht := pow_le_pow_left₀ (by positivity) hle e.b
    rw [he, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at ht
    exact (not_le_of_gt h.2) (by exact_mod_cast ht)

/-- A score leaf reached by a real point, in units of 1/S. -/
def Covered (n : ℕ) (B b : Exp) (u v w' : ℝ) : Prop :=
  ∃ (x X y Y z Z : ℕ) (a d c : Row),
    x ≤ u ∧ u ≤ X ∧ y ≤ v ∧ v ≤ Y ∧ z ≤ w' ∧ w' ≤ Z ∧
    row n B b x X a = true ∧ row n B b y Y d = true ∧ row n B b z Z c = true ∧
    ∃ D : ℕ, D = min (gap a) (min (gap d) (gap c)) ∧ 0 < D ∧
      grid B D a = true ∧ grid B D d = true ∧ grid B D c = true ∧
      S < S*(gain B b x X a + gain B b y Y d + gain B b z Z c)/D + phi a + phi d + phi c

theorem coverage {n : ℕ} {B b : Exp} {u v w' : ℝ}
    (hu : v ≤ u) (hv : w' ≤ v) (hw : 0 ≤ w') (hs : u+v+w' = 3*S)
    {x X z Z : ℕ} {tree : Tree} (h : visit n B b x X z Z tree = true)
    (hx : x ≤ u) (hX : u ≤ X) (hz : z ≤ w') (hZ : w' ≤ Z) :
    Covered n B b u v w' := by
  induction tree generalizing x X z Z with
  | x l r il ir =>
    rw [visit, Bool.and_eq_true] at h
    rcases le_total u (↑((x+X)/2 : ℕ) : ℝ) with hl | hr
    · exact il h.1 hx hl hz hZ
    · exact ir h.2 hr hX hz hZ
  | z l r il ir =>
    rw [visit, Bool.and_eq_true] at h
    rcases le_total w' (↑((z+Z)/2 : ℕ) : ℝ) with hl | hr
    · exact il h.1 hx hX hz hl
    · exact ir h.2 hx hX hr hZ
  | empty | score a d c =>
    have ht : x+z ≤ 3*S := by
      have : (x : ℝ)+z ≤ 3*S := by linarith
      exact_mod_cast this
    have lo : (↑(max z (3*S-X-Z)) : ℝ) ≤ v := by
      rw [Nat.cast_max, max_le_iff, Nat.sub_sub]
      refine ⟨hz.trans hv, ?_⟩
      by_cases he : X+Z ≤ 3*S
      · rw [Nat.cast_sub he]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he), Nat.cast_zero]; linarith
    have hi : v ≤ (↑(min X (3*S-x-z)) : ℝ) := by
      rw [Nat.cast_min, le_min_iff, Nat.sub_sub, Nat.cast_sub ht]
      push_cast
      exact ⟨hu.trans hX, by linarith⟩
    simp only [visit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    first
      | exact False.elim (h.elim (not_lt_of_ge ht) (not_lt_of_ge (by exact_mod_cast lo.trans hi)))
      | obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, ha⟩, hd⟩, hc⟩, hp⟩, ga⟩, gd⟩, gc⟩, hg⟩ := h
        exact ⟨_, _, _, _, _, _, _, _, _, hx, hX, lo, hi, hz, hZ,
          ha, hd, hc, _, rfl, hp, ga, gd, gc, hg⟩

end FW.Cells
