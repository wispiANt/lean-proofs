module

public import PolygonHulls.Bridge
public import OddHulls.A.Normalize
public import EvenHulls

/-! Even `k = 2 m ≥ 8`: the count formula of the even theorem, and ordered words that attain it. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PolygonHulls
open Real MeasureTheory
open OddHulls (tile)
open OddHulls.A (rot sim sim_facts sim_cell)
open EvenHulls (pathCenter stepDir)

variable {m s : ℕ}

/-! ### The count formula -/

theorem radius_even (m : ℕ) : radius (2 * m) = EvenHulls.radius m := by
  simp only [radius, EvenHulls.radius, EvenHulls.alpha]; push_cast; rfl

theorem halfWidth_even (m : ℕ) : halfWidth m = EvenHulls.base m := by
  simp only [halfWidth, EvenHulls.base, radius_even]

theorem cellArea_even (m : ℕ) : cellArea (2 * m) = EvenHulls.cellArea m := by
  simp only [cellArea, EvenHulls.cellArea, EvenHulls.alpha]; push_cast; ring

theorem scores_even (m s : ℕ) : scores m s = EvenHulls.scores m s := by
  simp only [scores, EvenHulls.scores, score, EvenHulls.score, radius_even]; rfl

/-- The even theorem in the common notation. -/
theorem count_formula {n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) : ∃ q : ℝ, IsGreatest (scores m (n - 1)) q ∧
    IsGreatest (values (2 * m) n) (1 + (halfWidth m * (n - 1 : ℕ) + q) / cellArea (2 * m)) := by
  rw [scores_even, values_even (by omega), halfWidth_even, cellArea_even]
  exact EvenHulls.maximum_of_grid_triples hm hn (EvenHulls.grid_triples hm _)

/-! ### Words are packings -/

theorem wordCell_even (hm : 0 < m) (h : ℕ → ℤ) (i : ℕ) :
    wordCell (2 * m) h i = EvenHulls.cell m (EvenHulls.radius m) (centre (2 * m) h i) (-EvenHulls.alpha m) := by
  have e := OddHulls.cell_eq_tile (k := 2 * m) (by omega) (centre (2 * m) h i) (-2)
  rw [wordCell_tile (by omega), tile_congr _ _ (w := -2), ← e, ← cell_even hm, ← radius_even]
  · rw [show (((-2 : ℤ) : ℝ) + 1) * (π / ((2 * m : ℕ) : ℝ)) = -EvenHulls.alpha m by
      rw [EvenHulls.alpha]; push_cast; ring]
    rfl
  · rw [show (i * ((2 * m : ℕ) : ℤ) - -2 : ℤ) = 2 * (i * m + 1) by push_cast; ring]; omega

/-- Neighbours of an ordered word have a common side. -/
theorem common_side (hm : 4 ≤ m) {h : ℕ → ℤ} (O : Ordered (2 * m) s h) {i : ℕ} (hi : i < s) : ∃ u < 2 * m, ∃ v < 2 * m,
    EvenHulls.side m (EvenHulls.radius m) (centre (2 * m) h i) (-EvenHulls.alpha m) u =
      EvenHulls.side m (EvenHulls.radius m) (centre (2 * m) h (i + 1)) (-EvenHulls.alpha m) v := by
  obtain ⟨h1, h2, h3⟩ := O.2.1 i hi
  rw [show (h i - i * ((2 * m : ℕ) : ℤ) : ℤ) = h i - 2 * (i * m) by push_cast; ring] at h1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, h i = 2 * j := ⟨(h i / 2).toNat, by omega⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have e : centre (2 * m) h (i + 1) - centre (2 * m) h i = unit (j * (π / m)) := by
    rw [centre, Finset.sum_range_succ, ← centre, add_sub_cancel_left, hj]
    congr 1; push_cast; field_simp
  rcases Nat.lt_or_ge j m with h4 | h4
  · exact ⟨j, by omega, j + m, by omega, EvenHulls.adjacent_cells hm ⟨j, h4⟩ e⟩
  · obtain rfl : j = m := by push_cast at h3; omega
    refine ⟨0 + j, by omega, 0, by omega, (EvenHulls.adjacent_cells hm ⟨0, by omega⟩ ?_).symm⟩
    rw [← neg_sub, e, mul_div_cancel₀ _ hm', stepDir]
    ext <;> simp [unit, EvenHulls.unit]

/-- A chain of neighbours links any two of its cells. -/
theorem linked_of_steps {r : Fin (s + 1) → Fin (s + 1) → Prop} (sym : ∀ i j, r i j → r j i)
    (step : ∀ i : Fin s, r i.castSucc i.succ) (i j : Fin (s + 1)) : Relation.ReflTransGen r i j := by
  have h : ∀ j, Relation.ReflTransGen r 0 j ∧ Relation.ReflTransGen r j 0 := fun j => by
    induction j using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih => exact ⟨ih.1.tail (step i), .head (sym _ _ (step i)) ih.2⟩
  exact (h i).2.trans (h j).1

theorem wordValues_subset_even (hm : 4 ≤ m) (s : ℕ) : wordValues (2 * m) s ⊆ values (2 * m) (s + 1) := by
  rintro _ ⟨h, O, C, rfl⟩
  rw [values_even (by omega)]
  refine ⟨EvenHulls.radius m, fun i => centre (2 * m) h i, fun _ => -EvenHulls.alpha m, 0,
    ⟨EvenHulls.radius_pos hm, fun i j hij => ?_, linked_of_steps ?_ fun i => common_side hm O i.2⟩, ?_⟩
  · simp only [← wordCell_even (show 0 < m by omega)]
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : i.val ≠ j.val) with h1 | h1
    · exact C i j h1 (by omega)
    · exact (C j i h1 (by omega)).symm
  · rintro i j ⟨u, hu, v, hv, e⟩; exact ⟨v, hv, u, hu, e.symm⟩
  · simp only [wordHull, wordCell_even (show 0 < m by omega)]; rfl

/-! ### A sorted walk, turned so that its first step has angle zero -/

/-- The first step index of a walk. -/
def start (f : Fin s → Fin m) : ℕ := if h : 0 < s then f ⟨0, h⟩ else 0

/-- The letters of a walk, turned back by its first step. -/
def letters (f : Fin s → Fin m) (i : ℕ) : ℤ := if h : i < s then 2 * ((f ⟨i, h⟩ : ℕ) - start f : ℤ) else 0

theorem letters_ordered {f : Fin s → Fin m} (hf : Monotone f) : Ordered (2 * m) s (letters f) := by
  have h0 : ∀ i (hi : i < s), start f ≤ f ⟨i, hi⟩ := fun i hi => by
    rw [start, dite_eq_left (by omega)]; exact hf (Fin.mk_le_mk.2 (Nat.zero_le i))
  refine ⟨fun hs => by simp [letters, start, hs], fun i hi => ?_, fun i j hij hj => ?_⟩
  · have h1 := h0 i hi
    have h2 := (f ⟨i, hi⟩).isLt
    rw [letters, dite_eq_left hi, show (i * ((2 * m : ℕ) : ℤ) : ℤ) = 2 * (i * m) by push_cast; ring]
    push_cast; omega
  · have h1 : (f ⟨i, hij.trans hj⟩ : ℕ) ≤ f ⟨j, hj⟩ := hf (Fin.mk_le_mk.2 hij.le)
    rw [letters, letters, dite_eq_left hj, dite_eq_left (hij.trans hj)]; omega

theorem centre_letters (hm : 0 < m) (f : Fin s → Fin m) {j : ℕ} (hj : j ≤ s) :
    centre (2 * m) (letters f) j = sim 1 (start f * (π / m)) 0 (pathCenter f j) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  induction j with
  | zero => simp [centre, sim, rot]; rfl
  | succ j ih =>
    have h1 := EvenHulls.pathCenter_next f ⟨j, hj⟩
    rw [centre, Finset.sum_range_succ, ← centre, ih (by omega), eq_add_of_sub_eq' h1, stepDir, letters,
      dite_eq_left (show j < s from hj)]
    simp only [sim, one_smul, add_zero, OddHulls.A.rot_add]
    congr 1
    change _ = rot _ (OddHulls.unit _)
    rw [OddHulls.A.rot_unit]
    change unit _ = unit _
    congr 1; push_cast; field_simp

theorem wordCell_letters (hm : 4 ≤ m) (f : Fin s → Fin m) {j : ℕ} (hj : j ≤ s) :
    wordCell (2 * m) (letters f) j = sim 1 (start f * (π / m)) 0 ''
      EvenHulls.cell m (EvenHulls.radius m) (pathCenter f j) (-EvenHulls.alpha m) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← cell_even (by omega)]
  have e := sim_cell (k := 2 * m) (by omega) (c := 1) (r := EvenHulls.radius m) (by rw [one_mul, ← radius_even]; rfl)
    (start f * (π / m)) 0 (pathCenter f j) (a := -EvenHulls.alpha m) (s := -1 - 2 * start f) (w := 0)
    (by rw [Chains.ang, EvenHulls.alpha]; push_cast; field_simp; ring) one_pos
  refine Eq.trans ?_ e.symm
  rw [wordCell_tile (by omega), centre_letters (by omega) f hj]
  refine tile_congr _ _ ?_
  rw [show (j * ((2 * m : ℕ) : ℤ) - (-1 - 2 * start f - 1) : ℤ) = 2 * (j * m + start f + 1) by push_cast; ring]
  omega

/-- The best count score is reached by an ordered word without overlaps. -/
theorem word_attains (hm : 4 ≤ m) {q : ℝ} (hq : IsGreatest (EvenHulls.scores m s) q) :
    ∃ x ∈ wordValues (2 * m) s, 1 + (EvenHulls.base m * s + q) / EvenHulls.cellArea m ≤ x := by
  obtain ⟨c, hc, he⟩ := hq.1
  obtain ⟨f, hf, hsum, hgap⟩ := EvenHulls.sorted_steps c hc fun d hd => he ▸ hq.2 ⟨d, hd.trans hc, rfl⟩
  have P := EvenHulls.sorted_packing hm hf hgap
  obtain ⟨S1, S2, S3, S4⟩ := sim_facts one_pos (start f * (π / m)) 0
  have W := fun j (hj : j ≤ s) => wordCell_letters hm f hj
  refine ⟨_, ⟨letters f, letters_ordered hf, fun i j hij hj => ?_, rfl⟩, ?_⟩
  · rw [W i (by omega), W j hj, S2, S2, Set.disjoint_image_iff S3]
    exact P.2.1 ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp [hij.ne])
  · have hull : wordHull (2 * m) s (letters f) = sim 1 (start f * (π / m)) 0 '' convexHull ℝ
        (⋃ j : Fin (s + 1), EvenHulls.cell m (EvenHulls.radius m) (pathCenter f j) (-EvenHulls.alpha m)) := by
      rw [S1, Set.image_iUnion, wordHull]
      exact congrArg _ (Set.iUnion_congr fun j => W j (by omega))
    have K := (Set.finite_range fun j : Fin (s + 1) => pathCenter f j).isCompact_convexHull ℝ
    have pos := EvenHulls.cellArea_pos hm
    rw [hull, W 0 (by omega), S4, S4, one_pow, one_mul, one_mul, EvenHulls.pathCenter_zero,
      EvenHulls.normalized_area hm, EvenHulls.hull_common_phase, EvenHulls.Crossing.normalized_width hm _ K
        (convex_convexHull ℝ _) ((Set.range_nonempty _).mono (subset_convexHull ℝ _)), he,
      ← div_self pos.ne', ← add_div]
    refine div_le_div_of_nonneg_right ?_ pos.le
    rw [add_comm (volume.real _), add_assoc]
    exact add_le_add le_rfl (EvenHulls.path_lower hm hf hsum)

/-- The unified theorem for even `k ≥ 8`. -/
theorem maximum_even {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) :
    ∃ q : ℝ, IsGreatest (wordValues (2 * m) (n - 1)) q ∧ IsGreatest (values (2 * m) n) q := by
  obtain ⟨q, hq, H⟩ := count_formula hm hn
  rw [scores_even] at hq
  rw [halfWidth_even, cellArea_even] at H
  obtain ⟨x, hx, hle⟩ := word_attains hm hq
  have sub := wordValues_subset_even hm (n - 1)
  rw [Nat.sub_add_cancel hn] at sub
  obtain rfl := le_antisymm (H.2 (sub hx)) hle
  exact ⟨_, ⟨hx, fun y hy => H.2 (sub hy)⟩, H⟩

end PolygonHulls
