module

public import PolygonHulls.Bridge
public import OddHulls.Main
public import EvenHulls.CellArea

/-! Odd `k`: the maximum is the best score of a sorted word with a base. Everything rests on `OddHulls`: the bound for
all arrangements, the best word `B.exists_top`, and its realization by a packing. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PolygonHulls
open Real MeasureTheory
open Chains (ang rad)
open OddHulls (cell2 pathValue hull2 Animal)

variable {k m : ℕ}

/-! ### The definitions agree -/

theorem based_iff {h : ℕ → ℤ} {a b : ℤ} : Based k m h a b ↔ OddHulls.B.Adm k m h a b :=
  ⟨fun H => ⟨H.word, H.sorted, H.first, H.last, H.base, H.legal⟩,
    fun H => ⟨H.word, H.sorted, H.first, H.last, H.base, H.legal⟩⟩

theorem cell2_area (k : ℕ) : 2 * cellArea k = cell2 k := by
  rw [cellArea, cell2, Chains.ang]; ring

theorem pathScore_eq (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : pathScore k m h a b = pathValue k m h a b := by
  rw [pathScore, cell2_area]; rfl

/-! ### Area of one cell -/

/-- The doubled area of a cell of apothem one half. Its corners are every second corner of a regular `2k`-gon. -/
theorem tile_area (hk : 5 ≤ k) : 2 * volume.real (OddHulls.tile k 0 0) = cell2 k := by
  have hr : 0 < rad k := (Chains.ang_facts hk).2.2.2.2.2.2.2.1
  set a : ℝ := ((0 : ℤ) + 1) * (π / k)
  let x (j : ℕ) : Point := EvenHulls.vertex k (rad k) 0 a (2 * j)
  have hx : OddHulls.vertex k (rad k) 0 a = x := funext fun j => by
    simp only [x, OddHulls.vertex, EvenHulls.vertex, OddHulls.unit, EvenHulls.unit]
    rw [show (j : ℝ) * (2 * π / k) = ((2 * j : ℕ) : ℝ) * (π / k) by push_cast; ring]
  have hp : EvenHulls.Fan.Positive x k := fun i j l hij hjl hl =>
    EvenHulls.positive_cell (by omega) hr a (2 * i) (2 * j) (2 * l) (by omega) (by omega) (by omega)
  have hc : x k = x 0 := by simpa using EvenHulls.vertex_period (by omega) (rad k) 0 a 0
  have d (i : ℕ) : EvenHulls.det (x i) (x (i + 1)) = rad k ^ 2 * sin (2 * ang k) := by
    rw [EvenHulls.vertex_det, Chains.ang]; push_cast; ring_nf
  have area := EvenHulls.Fan.closed_area (by omega) hp hc
  rw [← OddHulls.cell_eq_tile (by omega)]
  change 2 * volume.real (convexHull ℝ (OddHulls.vertex k (rad k) 0 a '' Set.Iio k)) = _
  rw [hx, area, Finset.sum_congr rfl fun i _ => d i, OddHulls.B.cell2_eq hk]
  simp; ring

theorem cell2_pos (hk : 5 ≤ k) : 0 < cell2 k := by
  have hr : 0 < rad k := (Chains.ang_facts hk).2.2.2.2.2.2.2.1
  have : 0 < sin (2 * ang k) := sin_pos_of_pos_of_lt_pi (by linarith [OddHulls.C.ang_pos hk])
    (by linarith [OddHulls.C.ang_le hk, pi_pos])
  have : (0 : ℝ) < k := by positivity
  rw [OddHulls.B.cell2_eq hk]; positivity

/-! ### The maximum -/

/-- No arrangement has a larger hull than the best word. -/
theorem hull2_le_top {h : ℕ → ℤ} {a b : ℤ} (hk : 5 ≤ k) (ho : Odd k) (T : OddHulls.B.Top k m h a b)
    {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} (hA : Animal k P σ) : hull2 k P σ ≤ pathValue k m h a b := by
  by_cases h1 : OddHulls.OneSided k P σ
  · obtain ⟨h', L, hL, he⟩ := OddHulls.A.polygon k m P σ hk ho hA h1
    exact he ▸ T.best h' L hL
  · have hm : 3 ≤ m := by
      by_contra hm
      exact h1 (OddHulls.A.small k m P σ hk ho (by omega) hA)
    rcases eq_or_ne k 5 with rfl | hne
    · obtain ⟨h', L, hL, hX⟩ := OddHulls.part_D m P σ hm hA h1
      exact hX.trans (T.best h' L hL)
    · obtain ⟨X, hX, h', L, hL, hv⟩ := OddHulls.part_C k m P σ (by obtain ⟨j, rfl⟩ := ho; omega) ho hm hA h1
      exact hX.le.trans (hv.trans (T.best h' L hL))

/-- The largest hull has the value of the best word. -/
theorem top_greatest {h : ℕ → ℤ} {a b : ℤ} (hk : 5 ≤ k) (ho : Odd k) (hm : 1 ≤ m) (T : OddHulls.B.Top k m h a b) :
    IsGreatest (values k (m + 1)) (pathValue k m h a b / cell2 k) := by
  have hc := cell2_pos hk
  have scale (x : ℝ) : x / volume.real (OddHulls.tile k 0 0) = 2 * x / cell2 k := by
    rw [← tile_area hk, mul_div_mul_left _ _ two_ne_zero]
  have ub : pathValue k m h a b / cell2 k ∈ upperBounds (values k (m + 1)) := by
    rintro _ ⟨r, p, a, i, hp, rfl⟩
    obtain ⟨P, σ, hA, he⟩ := OddHulls.A.normalize k (m + 1) r p a hk ho hp
    refine (he i).trans_le ?_
    rw [scale]
    exact div_le_div_of_nonneg_right (hull2_le_top hk ho T hA) hc.le
  have A := T.adm
  obtain ⟨L, hL, hv⟩ := OddHulls.B.path_polygon hk ho hm A.word A.sorted A.first A.last A.base A.legal
  obtain ⟨g, gO, gC, gB⟩ := OddHulls.B.realize k m hk ho
  have mem := OddHulls.wordValues_subset OddHulls.B.word_packing m hk ho ⟨g, gO, gC, rfl⟩
  rw [OddHulls.wordCell_zero (by omega), scale] at mem
  have le := div_le_div_of_nonneg_right (hv.trans (gB h L hL)) hc.le
  exact ⟨le_antisymm le (ub mem) ▸ mem, ub⟩

/-- **Odd `k ≥ 5`.** The maximum is the best score of a sorted word with a base. -/
theorem path_formula {n : ℕ} (hk : 5 ≤ k) (ho : Odd k) (hn : 2 ≤ n) : ∃ q : ℝ, IsGreatest (pathScores k (n - 1)) q ∧
    IsGreatest (values k n) (q / (2 * cellArea k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h, a, b, T⟩ := OddHulls.B.exists_top hk ho (show 1 ≤ m by omega)
  refine ⟨pathValue k m h a b, ⟨⟨h, a, b, based_iff.2 T.adm, (pathScore_eq ..).symm⟩, ?_⟩, ?_⟩
  · rintro _ ⟨h', a', b', H, rfl⟩
    rw [pathScore_eq]; exact T.max h' a' b' (based_iff.1 H)
  · rw [cell2_area]; exact top_greatest hk ho (by omega) T

end PolygonHulls
