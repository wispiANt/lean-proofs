module

public import FixedProof.Step.Two
public import FixedProof.Step.Unit
public import FixedProof.Step.WidthB

@[expose] public section

/-! Proposition 36, the new cut `[m'] = ([m] \ H_B) ∪ H_O` with one of the slabs empty, and (11.2). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- **(11.2)** -/
theorem inside_shift {a b : ℕ} (h0 : a = 0 ∨ b = 0) (ha : a ≤ m) (X : Finset (Fin n)) :
    ((X ∩ inside n (m - a + b)).card : ℝ) = (X ∩ inside n m).card - lin (slab m a b) X := by
  rw [lin_slab ha]
  rcases h0 with rfl | rfl
  · have h1 := card_inside_add (m := m) (l := b) X
    have h2 : (X ∩ seg n (m - 0) m).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx; have := mem_seg.mp (mem_inter.mp hx).2; omega
    rw [h2, Nat.sub_zero, h1]; push_cast; ring
  · have h1 := card_inside_add (m := m - a) (l := a) X
    have h2 : (X ∩ seg n m (m + 0)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx; have := mem_seg.mp (mem_inter.mp hx).2; omega
    rw [Nat.sub_add_cancel ha] at h1
    rw [h2, add_zero, h1]; push_cast; ring

namespace Cut

/-- ranks and weights at an offset `j` with `|j| ≤ N ≤ 1 / H` -/
theorem rank_weight (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {N : ℕ} (hN : (N : ℝ) * HH h m ≤ 1) {j : ℤ} (hj : |j| ≤ N) :
    ((rank K j : ℕ) : ℤ) = K + j ∧ rank K j ≤ m ∧ rank K j ≤ d ∧ d - rank K j ≤ n - m ∧
      Real.exp (-(2000 * r ^ 2)) * weight n d m K ≤ weight n d m (rank K j) ∧ weight n d m (rank K j) ≤ Real.exp (2000 * r ^ 2) * weight n d m K := by
  have g := c.rank_down hs hN
  have hj' := abs_le.mp hj
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg j)
  have iH : (i : ℝ) * HH h m ≤ 1 := le_trans (by have := c.HH0; gcongr; omega) hN
  have gi := c.rank_down hs iH
  refine ⟨by unfold rank; omega, by unfold rank; omega, by unfold rank; omega, by unfold rank; omega, ?_⟩
  rcases abs_choice j with h | h
  · rw [show rank K j = K + i by unfold rank; omega]; exact ⟨gi.2.2.2.2.2.2.1, gi.2.2.2.2.2.2.2⟩
  · rw [show rank K j = K - i by unfold rank; omega]; exact ⟨gi.2.2.2.2.1, gi.2.2.2.2.2.1⟩

/-- the sets of a rank at the new width come from offsets that are not large -/
theorem far (c : Cut r n t u d m K h η F) {m₀ a b : ℕ} (h0 : a = 0 ∨ b = 0) (ha : a ≤ m₀) (hm : m = m₀ - a + b) (hb : m₀ + b ≤ n) {y : ℕ} {z D : ℝ}
    (hD : 0 < D) (hyz : (y : ℝ) ≤ z) (h1 : K + y ≤ m) (h2 : K + y ≤ d) (h3 : d - (K + y) ≤ n - m) (hs : ((a : ℝ) + b) * (2 * h + 2 * z / m) ≤ D / 2) :
    pr n d (fun X => (X ∩ inside n m).card = K + y ∧ D ≤ |lin (slab m₀ a b) X - ((a : ℝ) - b) / r|) ≤ weight n d m (K + y) * (4 * ((a : ℝ) + b) / D ^ 2) := by
  have hp : |((K + y : ℕ) : ℝ) - K| ≤ z := by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact hyz
  rcases h0 with rfl | rfl
  · have cQ : (seg n m₀ (m₀ + b)).card = b := by rw [card_seg'' hb]; omega
    have := c.slab_dev (Q := seg n m₀ (m₀ + b)) (.inl (seg_in (by omega))) hD hp h1 h2 h3 (by rw [cQ]; simpa using hs)
    rw [cQ] at this
    refine le_trans (pr_mono fun X _ hX => ⟨hX.1, hX.2.trans_eq ?_⟩) (this.trans_eq (by simp))
    have e : (X ∩ seg n (m₀ - 0) m₀).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx; have := mem_seg.mp (mem_inter.mp hx).2; omega
    rw [lin_slab ha, e, ← abs_neg]; congr 1; push_cast; ring
  · have cQ : (seg n (m₀ - a) m₀).card = a := by rw [card_seg'' (by omega)]; omega
    have := c.slab_dev (Q := seg n (m₀ - a) m₀) (.inr (seg_out (by omega))) hD hp h1 h2 h3 (by rw [cQ]; simpa using hs)
    rw [cQ] at this
    refine le_trans (pr_mono fun X _ hX => ⟨hX.1, hX.2.trans_eq ?_⟩) (this.trans_eq (by simp))
    have e : (X ∩ seg n m₀ (m₀ + 0)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx; have := mem_seg.mp (mem_inter.mp hx).2; omega
    rw [lin_slab ha, e]; congr 1; push_cast; ring

/-- comparison of the two widths: if at every rank `K' + y`, `y ∈ I`, a proportion `lam` has `P`, then the sets with `P` in these ranks occupy a
fixed proportion of some rank `K + j`, `|j| ≤ M`, at the old width -/
theorem compare (c' : Cut r n t u d m K h η F) (hs' : 1000000 * r * η ≤ 1) {m₀ K₀ a b M : ℕ} (h0 : a = 0 ∨ b = 0) (ha : a ≤ m₀) (hm : m = m₀ - a + b)
    (hb : m₀ + b ≤ n) (hK : (K : ℝ) = K₀ - ((a : ℝ) - b) / r) (P : Finset (Fin n) → Prop) (I : Finset ℕ) {z D lam β : ℝ} (hz : ∀ y ∈ I, (y : ℝ) ≤ z)
    (hzH : z * HH h m ≤ 1) (hD : 0 < D) (hDM : D ≤ M - z) (hsD : ((a : ℝ) + b) * (2 * h + 2 * z / m) ≤ D / 2) (hl : 4 * ((a : ℝ) + b) / D ^ 2 ≤ lam / 2)
    (low : ∀ y ∈ I, lam * weight n d m (K + y) ≤ pr n d (fun X => (X ∩ inside n m).card = K + y ∧ P X))
    (near : ∀ j : ℤ, |j| ≤ M → pr n d (fun X => (X ∩ inside n m₀).card = rank K₀ j ∧ (∃ y ∈ I, (X ∩ inside n m).card = K + y) ∧ P X) ≤ β) :
    lam / 2 * ∑ y ∈ I, weight n d m (K + y) ≤ (2 * M + 1) * β := by
  have H0 := c'.HH0
  have one : ∀ y ∈ I, lam / 2 * weight n d m (K + y) ≤
      pr n d (fun X => (X ∩ inside n m).card = K + y ∧ (|((X ∩ inside n m₀).card : ℤ) - K₀| ≤ M ∧ P X)) := fun y hy => by
    have yH : (y : ℝ) * HH h m ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (hz y hy) H0.le) hzH
    obtain ⟨_, g2, g3, _⟩ := c'.rank_down hs' yH
    have hdm := c'.hdm
    have f := c'.far h0 ha hm hb hD (hz y hy) g2 g3 (by omega) hsD
    have w0 := weight_nonneg n d m (K + y)
    have f' : weight n d m (K + y) * (4 * ((a : ℝ) + b) / D ^ 2) ≤ weight n d m (K + y) * (lam / 2) := mul_le_mul_of_nonneg_left hl w0
    have s : pr n d (fun X => (X ∩ inside n m).card = K + y ∧ P X) ≤
        pr n d (fun X => (X ∩ inside n m).card = K + y ∧ (|((X ∩ inside n m₀).card : ℤ) - K₀| ≤ M ∧ P X)) +
          pr n d (fun X => (X ∩ inside n m).card = K + y ∧ D ≤ |lin (slab m₀ a b) X - ((a : ℝ) - b) / r|) := by
      refine le_trans (pr_mono fun X _ hX => ?_) (pr_or _ _)
      by_cases h1 : |((X ∩ inside n m₀).card : ℤ) - K₀| ≤ M
      · exact .inl ⟨hX.1, h1, hX.2⟩
      · refine .inr ⟨hX.1, ?_⟩
        have e := inside_shift (m := m₀) h0 ha X
        rw [← hm, hX.1] at e
        have h2 : (M : ℝ) < |((X ∩ inside n m₀).card : ℝ) - K₀| := by exact_mod_cast not_le.mp h1
        have h3 : lin (slab m₀ a b) X - ((a : ℝ) - b) / r = (((X ∩ inside n m₀).card : ℝ) - K₀) - y := by push_cast at e; linarith
        rw [h3]
        have h4 := abs_sub_abs_le_abs_sub (((X ∩ inside n m₀).card : ℝ) - K₀) y
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ y)] at h4
        linarith [hz y hy]
    linarith [low y hy]
  rw [mul_sum]
  refine (sum_le_sum one).trans ?_
  rw [sum_pr I _ fun y _ y' _ hne X h1 h2 => hne (by omega)]
  refine le_trans (pr_mono fun X _ hX => ?_) ((pr_bUnion (Icc (-(M : ℤ)) M)
    fun j X => (X ∩ inside n m₀).card = rank K₀ j ∧ (∃ y ∈ I, (X ∩ inside n m).card = K + y) ∧ P X).trans ?_)
  · obtain ⟨y, hy, h1, h2, h3⟩ := hX
    exact ⟨_, mem_Icc.mpr (abs_le.mp h2), by unfold rank; omega, ⟨y, hy, h1⟩, h3⟩
  · refine (sum_le_card_nsmul _ _ β fun j hj => near j (abs_le.mpr (mem_Icc.mp hj))).trans_eq ?_
    rw [nsmul_eq_mul, Int.card_Icc]; congr 1
    have : ((M : ℤ) + 1 - -M).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring

end Cut
end Last
