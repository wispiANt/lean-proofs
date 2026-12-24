module

public import PolygonHulls.Statement
public import OddHulls.Assembly
public import EvenHulls.Common

/-! The definitions agree with those of the even and the odd theorem, and the word values form a finite set. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PolygonHulls
open Real MeasureTheory
open OddHulls (tile)

variable {k m : ℕ}

/-! ### Packings -/

theorem values_odd (k n : ℕ) : values k n = OddHulls.values k n := rfl

theorem vertex_even (hm : 0 < m) : vertex (2 * m) = EvenHulls.vertex m := by
  have : (m : ℝ) ≠ 0 := by positivity
  funext r p a j
  simp only [vertex, EvenHulls.vertex, unit, EvenHulls.unit]
  rw [show (2 * π / ((2 * m : ℕ) : ℝ)) = π / m by push_cast; field_simp]

theorem cell_even (hm : 0 < m) : cell (2 * m) = EvenHulls.cell m := by
  funext r p a; rw [cell, vertex_even hm]; rfl

theorem side_even (hm : 0 < m) : side (2 * m) = EvenHulls.side m := by
  funext r p a j; rw [side, vertex_even hm]; rfl

theorem packing_even (hm : 0 < m) {n : ℕ} (r : ℝ) (p : Fin n → Point) (a : Fin n → ℝ) :
    packing (2 * m) r p a ↔ EvenHulls.packing m r p a := by
  simp only [packing, EvenHulls.packing, cell_even hm, side_even hm]

/-- The packings of the even theorem are the packings with `k = 2 m`. -/
theorem values_even (hm : 0 < m) (n : ℕ) : values (2 * m) n = EvenHulls.values m n := by
  simp only [values, EvenHulls.values, packing_even hm, cell_even hm]

/-! ### Words -/

theorem centre_odd (k : ℕ) (h : ℕ → ℤ) : centre k h = OddHulls.centre k h := rfl

theorem tile_congr (k : ℕ) (p : Point) {z w : ℤ} (h : (z - w) % 2 = 0) : tile k p z = tile k p w := by
  unfold tile; congr 1; ext q
  constructor <;> rintro ⟨j, hj, rfl⟩ <;> exact ⟨j, by omega, rfl⟩

theorem wordCell_tile (hk : 0 < k) (h : ℕ → ℤ) (i : ℕ) : wordCell k h i = tile k (centre k h i) (i * k) := by
  have : (k : ℝ) ≠ 0 := by positivity
  rw [← OddHulls.cell_eq_tile hk, wordCell]
  rw [show π / k + i * π = (((i * k : ℤ) : ℝ) + 1) * (π / k) by push_cast; field_simp; ring]
  rfl

theorem wordCell_odd (ho : Odd k) (h : ℕ → ℤ) (i : ℕ) : wordCell k h i = OddHulls.wordCell k h i := by
  obtain ⟨p, hp⟩ := ho
  rw [wordCell_tile (by omega), OddHulls.wordCell_eq_tile (by omega), centre_odd]
  refine tile_congr k _ ?_
  rw [hp, show (i * ((2 * p + 1 : ℕ) : ℤ) - i : ℤ) = 2 * (i * p) by push_cast; ring]
  omega

theorem ordered_odd (ho : Odd k) (h : ℕ → ℤ) : Ordered k m h ↔ OddHulls.Ordered k m h := by
  obtain ⟨p, hp⟩ := ho
  have e : ∀ i : ℕ, (h i - i * k) % 2 = 0 ↔ (h i - i) % 2 = 0 := fun i => by
    rw [hp, show (h i - i * ((2 * p + 1 : ℕ) : ℤ) : ℤ) = h i - i - 2 * (i * p) by push_cast; ring]
    omega
  simp only [Ordered, OddHulls.Ordered, e]

/-- For odd `k` the words, their cells and their values are those of the odd theorem. -/
theorem wordValues_odd (ho : Odd k) (m : ℕ) : wordValues k m = OddHulls.wordValues k m := by
  simp only [wordValues, OddHulls.wordValues, ordered_odd ho, Clear, OddHulls.Clear, wordHull, OddHulls.wordHull,
    wordCell_odd ho]

/-- There are finitely many values of words, since only `m` letters in `[-1, k]` are used. -/
theorem wordValues_finite (k m : ℕ) : (wordValues k m).Finite := by
  let ext (f : Fin m → Set.Icc (-1 : ℤ) k) (i : ℕ) : ℤ := if hi : i < m then f ⟨i, hi⟩ else 0
  refine (Set.finite_range fun f => volume.real (wordHull k m (ext f)) / volume.real (wordCell k (ext f) 0)).subset ?_
  rintro _ ⟨h, ho, -, rfl⟩
  refine ⟨fun i => ⟨h i, (ho.2.1 i i.2).2⟩, ?_⟩
  have hw : ∀ i ≤ m, wordCell k (ext fun i => ⟨h i, (ho.2.1 i i.2).2⟩) i = wordCell k h i := fun i hi => by
    have : centre k (ext fun i => ⟨h i, (ho.2.1 i i.2).2⟩) i = centre k h i := Finset.sum_congr rfl fun j hj => by
      simp [ext, (Finset.mem_range.1 hj).trans_le hi]
    simp only [wordCell, this]
  simp only [wordHull, hw 0 (Nat.zero_le m), fun i : Fin (m + 1) => hw i (Nat.le_of_lt_succ i.2)]

end PolygonHulls
