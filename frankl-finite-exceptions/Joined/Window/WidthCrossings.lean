module

public import Joined.Window.WidthBand
public import Joined.Window.WidthSlab

@[expose] public section

open Finset

namespace Window

/-- A row leaving the source block from a negative rank must have a slab
count at least its distance from rank zero away from the width increment. -/
theorem width_crossing_deviation (a : Parameters) (K v : ℕ)
    (X : Row a.n) (hSize : X.card = a.d) {j : ℤ} {R : ℝ}
    (hj : R ≤ -(j : ℝ)) :
    let old := Split.pure a K
    let new := Split.pure a (K + v)
    let slab := initialSegment a.n new.m \ initialSegment a.n old.m
    (old.offset X = j → X ∉ block a (K + v) →
      R ≤ |((slab ∩ X).card : ℝ) - v|) ∧
    (new.offset X = j → X ∉ block a K →
      R ≤ |((slab ∩ X).card : ℝ) - v|) := by
  dsimp only
  let old := Split.pure a K
  let new := Split.pure a (K + v)
  let slab := initialSegment a.n new.m \ initialSegment a.n old.m
  have hΔ₀ : new.offset X - old.offset X = ((slab ∩ X).card : ℤ) - v :=
    offset_add_slab a K v X
  have hΔ : (new.offset X : ℝ) - (old.offset X : ℝ) =
      ((slab ∩ X).card : ℝ) - v := by exact_mod_cast hΔ₀
  have hPos (L : ℕ) (h : X ∉ block a L) :
      0 < ((Split.pure a L).offset X : ℝ) := by
    have hPrefix : L < prefixCount (width a L) X := by
      by_contra! hLe
      exact h (mem_block.mpr ⟨hSize, hLe⟩)
    apply Int.cast_pos.mpr
    change (0 : ℤ) < (prefixCount (width a L) X : ℤ) - L
    omega
  constructor
  · intro hOld hMiss
    have hNew := hPos (K + v) hMiss
    change old.offset X = j at hOld
    rw [hOld] at hΔ
    exact (show R ≤ ((slab ∩ X).card : ℝ) - v by linarith).trans (le_abs_self _)
  · intro hNew hMiss
    have hOld := hPos K hMiss
    change new.offset X = j at hNew
    rw [hNew] at hΔ
    exact (show R ≤ -(((slab ∩ X).card : ℝ) - v) by linarith).trans (neg_le_abs _)

/-- The same conditional crossing bound serves both directions of the width
move. The source rank determines which slab mean and variance to use. -/
theorem width_rank_misses_le (a : Parameters) (K v : ℕ)
    (forward : Bool) (j : ℤ) (μ R : ℝ) (hR : 0 < R)
    (hj : R ≤ -(j : ℝ)) (hMean : |μ - v| ≤ R / 2) :
    let old := Split.pure a K
    let new := Split.pure a (K + v)
    let slab := initialSegment a.n new.m \ initialSegment a.n old.m
    let source := if forward then old else new
    let target := if forward then K + v else K
    (∑ X ∈ source.rank j, (((slab ∩ X).card : ℝ) - μ)^2) ≤
        (source.rank j).card * μ →
    (((source.rank j).filter (fun X => X ∉ block a target)).card : ℝ) ≤
      (4 * μ / R^2) * (source.rank j).card := by
  dsimp only
  let old := Split.pure a K
  let new := Split.pure a (K + v)
  let slab := initialSegment a.n new.m \ initialSegment a.n old.m
  let source := if forward then old else new
  let target := if forward then K + v else K
  change (∑ X ∈ source.rank j, (((slab ∩ X).card : ℝ) - μ)^2) ≤
    (source.rank j).card * μ → _
  intro hCost
  have hSub : (source.rank j).filter (fun X => X ∉ block a target) ⊆
      (source.rank j).filter (fun X => R ≤ |((slab ∩ X).card : ℝ) - v|) := by
    intro X hX
    obtain ⟨hRank, hMiss⟩ := mem_filter.mp hX
    obtain ⟨hSlice, hOffset⟩ := mem_filter.mp hRank
    have hCross := width_crossing_deviation a K v X (mem_slice.mp hSlice) hj
    refine mem_filter.mpr ⟨hRank, ?_⟩
    cases forward
    · exact hCross.2 hOffset hMiss
    · exact hCross.1 hOffset hMiss
  have hCount := slab_crossing_bound (source.rank j) slab μ (v : ℝ) R hR.le hMean hCost
  have hCard : (((source.rank j).filter (fun X => X ∉ block a target)).card : ℝ) ≤
      ((source.rank j).filter (fun X => R ≤ |((slab ∩ X).card : ℝ) - v|)).card := by
    exact_mod_cast card_le_card hSub
  change (((source.rank j).filter (fun X => X ∉ block a target)).card : ℝ) ≤
    (4 * μ / R^2) * (source.rank j).card
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hR)]
  exact (mul_le_mul_of_nonneg_right hCard (sq_nonneg R)).trans (by
    exact hCount.trans_eq (by ring))

/-- The slab lies in the outside part of the smaller split and in the
inside part of the larger split. Its cardinality is exactly `r * v`. -/
theorem pure_width_slab {a : Parameters} (K v : ℕ)
    (hm : width a (K + v) ≤ a.n) :
    let old := Split.pure a K
    let new := Split.pure a (K + v)
    let slab := initialSegment a.n new.m \ initialSegment a.n old.m
    slab ⊆ (initialSegment a.n old.m)ᶜ ∧
      slab ⊆ initialSegment a.n new.m ∧ slab.card = a.r * v := by
  dsimp only
  let I := initialSegment a.n (width a K)
  let J := initialSegment a.n (width a (K + v))
  have hWidth : width a K ≤ width a (K + v) := by
    unfold width
    rw [Nat.mul_add]
    omega
  have hIJ : I ⊆ J := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.trans_le hWidth⟩
  change J \ I ⊆ Iᶜ ∧ J \ I ⊆ J ∧ (J \ I).card = _
  refine ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset hIJ]
  have hI : I.card = width a K := card_initialSegment (hWidth.trans hm)
  have hJ : J.card = width a (K + v) := card_initialSegment hm
  rw [hI, hJ]
  unfold width
  rw [Nat.mul_add]
  omega

/-- A source rank on the smaller side samples the slab from its outside
part. Here `k` and `l` are the rank's actual inside and outside sizes. -/
theorem width_rank_misses_outside {a : Parameters} (K v k l : ℕ)
    (hd : k + l = a.d) (hm : width a (K + v) ≤ a.n) (hl : 2 ≤ l)
    (hPop : l ≤ ((initialSegment a.n (width a K))ᶜ).card) {R : ℝ}
    (hR : 0 < R) (hj : R ≤ (K : ℝ) - k) :
    let old := Split.pure a K
    let μ := (a.r * v : ℕ) * (l : ℝ) / ((initialSegment a.n old.m)ᶜ).card
    |μ - v| ≤ R / 2 →
      (((old.rank ((k : ℤ) - K)).filter
        (fun X => X ∉ block a (K + v))).card : ℝ) ≤
        (4 * μ / R^2) * (old.rank ((k : ℤ) - K)).card := by
  let old := Split.pure a K
  let new := Split.pure a (K + v)
  let slab := initialSegment a.n new.m \ initialSegment a.n old.m
  obtain ⟨hOut, _, hSlab⟩ := pure_width_slab K v hm
  dsimp only
  intro hMean
  have hCost := rank_slab_variance_outside old hd hOut hl hPop
  change slab.card = a.r * v at hSlab
  have hj' : R ≤ -((((k : ℤ) - K : ℤ) : ℝ)) := by push_cast at hj ⊢; linarith only [hj]
  have h := width_rank_misses_le a K v true ((k : ℤ) - K)
    ((slab.card : ℝ) * l / ((initialSegment a.n old.m)ᶜ).card) R hR hj'
    (by rw [hSlab]; exact hMean) hCost
  change (((old.rank ((k : ℤ) - K)).filter (fun X => X ∉ block a (K + v))).card : ℝ) ≤
    (4 * ((slab.card : ℝ) * l / ((initialSegment a.n old.m)ᶜ).card) / R^2) *
      (old.rank ((k : ℤ) - K)).card at h
  rwa [hSlab] at h

/-- In the reverse move the larger source split samples the same slab
from its inside part. -/
theorem width_rank_misses_inside {a : Parameters} (K v k l : ℕ)
    (hd : k + l = a.d) (hm : width a (K + v) ≤ a.n) (hk : 2 ≤ k)
    (hPop : k ≤ (initialSegment a.n (width a (K + v))).card) {R : ℝ}
    (hR : 0 < R) (hj : R ≤ ((K + v : ℕ) : ℝ) - k) :
    let new := Split.pure a (K + v)
    let μ := (a.r * v : ℕ) * (k : ℝ) / (initialSegment a.n new.m).card
    |μ - v| ≤ R / 2 →
      (((new.rank ((k : ℤ) - (K + v : ℕ))).filter
        (fun X => X ∉ block a K)).card : ℝ) ≤
        (4 * μ / R^2) * (new.rank ((k : ℤ) - (K + v : ℕ))).card := by
  let old := Split.pure a K
  let new := Split.pure a (K + v)
  let slab := initialSegment a.n new.m \ initialSegment a.n old.m
  obtain ⟨_, hIn, hSlab⟩ := pure_width_slab K v hm
  dsimp only
  intro hMean
  have hCost := rank_slab_variance_inside new hd hIn hk hPop
  change slab.card = a.r * v at hSlab
  have hj' : R ≤ -((((k : ℤ) - (K + v : ℕ) : ℤ) : ℝ)) := by push_cast at hj ⊢; linarith only [hj]
  have h := width_rank_misses_le a K v false ((k : ℤ) - (K + v : ℕ))
    ((slab.card : ℝ) * k / (initialSegment a.n new.m).card) R hR hj'
    (by rw [hSlab]; exact hMean) hCost
  change (((new.rank ((k : ℤ) - (K + v : ℕ))).filter (fun X => X ∉ block a K)).card : ℝ) ≤
    (4 * ((slab.card : ℝ) * k / (initialSegment a.n new.m).card) / R^2) *
      (new.rank ((k : ℤ) - (K + v : ℕ))).card at h
  rwa [hSlab] at h

end Window
