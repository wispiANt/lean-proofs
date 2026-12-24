module

public import OddHulls.B.Range
public import OddHulls.B.Clear
public import EvenHulls.CutsFan

/-! `realize`: one ordered word without overlaps has a hull at least as large as every polygon of `𝒫_m`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real MeasureTheory
open Chains (ang rad pos Label)

variable {k m : ℕ} {h : ℕ → ℤ}

theorem wordHull_compact (k m : ℕ) (h : ℕ → ℤ) : IsCompact (wordHull k m h) := by
  have : wordHull k m h = convexHull ℝ (⋃ i : Fin (m + 1), vertex k (radius k) (centre k h i) ((i + 1) * (π / k)) '' Set.Iio k) := by
    rw [wordHull]
    refine subset_antisymm (convexHull_min (Set.iUnion_subset fun i => ?_) (convex_convexHull ℝ _))
      (convexHull_mono (Set.iUnion_mono fun i => subset_convexHull ℝ _))
    exact convexHull_mono (Set.subset_iUnion (fun i : Fin (m + 1) =>
      vertex k (radius k) (centre k h i) ((i + 1) * (π / k)) '' Set.Iio k) i)
  rw [this]
  exact (Set.finite_iUnion fun i => (Set.finite_Iio k).image _).isCompact_convexHull ℝ

/-- The hull of the cells contains every polygon of the word. -/
theorem value_le_hull (hk : 5 ≤ k) {L : List Label} (P : Chains.Polygon k m h L) :
    Chains.value k h L ≤ 2 * volume.real (wordHull k m h) := by
  have h3 := P.three
  set x : ℕ → Point := fun i => pos k h (L.getD (if i < L.length then i else 0) (0, 0)) with hx
  have x1 : ∀ i < L.length, x i = pos k h (L.getD i (0, 0)) := fun i hi => by rw [hx]; simp only [hi, ite_true]
  have x2 : x L.length = pos k h (L.getD 0 (0, 0)) := by rw [hx]; simp only [lt_irrefl, ite_false]
  have hpos : EvenHulls.Fan.Positive x L.length := by
    intro a b c hab hbc hc
    rw [x1 a (by omega), x1 b (by omega), x1 c hc, List.getD_eq_getElem _ _ (by omega : a < L.length),
      List.getD_eq_getElem _ _ (by omega : b < L.length), List.getD_eq_getElem _ _ hc]
    refine P.convex _ _ _ ?_
    simpa using List.map_getElem_sublist (l := L) (is := [⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩])
      (by simp [hab, hbc, hab.trans hbc])
  have area := EvenHulls.Fan.closed_area h3 hpos (by rw [x2, x1 0 (by omega)])
  have hv : Chains.value k h L = ∑ i ∈ Finset.range L.length, EvenHulls.det (x i) (x (i + 1)) := by
    rw [Chains.value, area2_sum (0, 0) (pos k h) L (by rintro rfl; simp at h3)]
    obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 := ⟨L.length - 1, by omega⟩
    rw [hn, Finset.sum_range_succ, ← hn, x2, x1 n (by omega), hn, Nat.add_sub_cancel]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) rfl
    have := Finset.mem_range.mp hi
    rw [x1 i (by omega), x1 (i + 1) (by omega)]; rfl
  have sub : convexHull ℝ (x '' Set.Iio L.length) ⊆ wordHull k m h := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i, hi, rfl⟩
    rw [x1 i hi, List.getD_eq_getElem _ _ hi]
    obtain ⟨c1, c2⟩ := P.corner _ (List.getElem_mem hi)
    refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨⟨(L[i]).1, by omega⟩, ?_⟩)
    rw [wordCell_eq_tile (by omega)]
    exact subset_convexHull ℝ _ ⟨(L[i]).2, c2, rfl⟩
  have := measureReal_mono (μ := volume) sub (wordHull_compact k m h).measure_lt_top.ne
  rw [hv]; linarith

theorem realize : Target.realize := by
  intro k m hk ho
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => 0, ⟨fun h => absurd h (lt_irrefl 0), fun i hi => absurd hi (Nat.not_lt_zero i), fun i j _ hj =>
      absurd hj (Nat.not_lt_zero j)⟩, fun i j hij hj => by omega, fun h' L P => ?_⟩
    have e : wordHull k 0 (fun _ => 0) = wordHull k 0 h' := by
      refine congrArg (convexHull ℝ) (Set.iUnion_congr fun i => ?_)
      have : (i : ℕ) = 0 := by omega
      rw [wordCell, wordCell, this, centre, centre, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
    rw [e]; exact value_le_hull hk P
  · obtain ⟨h, a, b, A, O, J, W, B⟩ := exists_ordered hk ho hm
    refine ⟨h, O, clear_of hk ho A.word A.sorted J W, fun h' L P => (B h' L P).trans ?_⟩
    obtain ⟨L', P', hv⟩ := path_polygon hk ho hm A.word A.sorted A.first A.last A.base A.legal
    exact hv.trans (value_le_hull hk P')

end OddHulls.B
