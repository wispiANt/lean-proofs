module

public import Mathlib.Data.Finset.SymmDiff
public import Joined.Window.Diagonal
public import Joined.Window.Minimize
public import Joined.Window.ShortWidth

@[expose] public section

open Filter Finset
open scoped Topology BigOperators symmDiff

namespace Window

theorem relDistance_triangle {n : ℕ} (A B C : Family n) :
    relDistance A C ≤ relDistance A B + relDistance B C :=
  (card_le_card (symmDiff_triangle (a := A) (b := B) (c := C))).trans (card_union_le _ _)

theorem card_le_relDistance_add {n : ℕ} (A B : Family n) :
    A.card ≤ relDistance A B + B.card := by
  have h : A ⊆ (A \ B) ∪ B := by
    intro X hX
    by_cases hXB : X ∈ B
    · exact mem_union_right _ hXB
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hX, hXB⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_le_card subset_union_left) _))

theorem relClose_move (s : Sequence) (K₀ K : ℕ → ℕ) (h : RelClose s K₀)
    (hMove : LittleO (fun i => (relDistance (block (s.params i) (K₀ i))
      (block (s.params i) (K i)) : ℝ)) (fun i => (block (s.params i) (K₀ i)).card)) :
    RelClose s K := by
  intro ε hε
  have hp : 0 < ε / 4 := by positivity
  filter_upwards [h (ε/4) hp, hMove (ε/4) hp, hMove (1/2) (by norm_num)] with i hi hj hk
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hi hj hk ⊢
  let D := s.family i
  let A := block (s.params i) (K₀ i)
  let B := block (s.params i) (K i)
  have hCard : (A.card : ℝ) ≤ (relDistance A B : ℝ) + B.card := by
    exact_mod_cast card_le_relDistance_add A B
  have hClose : (A.card : ℝ) ≤ 2 * B.card := by linarith
  calc
    _ ≤ (relDistance D A : ℝ) + (relDistance A B : ℝ) := by
      exact_mod_cast relDistance_triangle D A B
    _ ≤ (ε / 2) * A.card := by linarith
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hClose (by positivity : 0 ≤ ε / 2)]

/-- Lemma 22.2, with its preceding rank and width estimates exposed as
internal proof dependencies. -/
theorem penalized_width (hRank : Stmt_21_1) (hChange : Stmt_21_2) : Stmt_22_2 := by
  intro c₁ δ₀ hc₁ hδ s K₀ hs _ hPure hA hClose
  let a := s.params
  let b₀ i := Split.pure (a i) (K₀ i)
  let H i := (b₀ i).H
  let U := ShortWidth s δ₀ K₀
  have hscale : Tendsto (fun i => U i * H i) atTop (𝓝 0) :=
    short_width_scale_small hs hPure hc₁ hδ.1 hA hRank hClose
  have hpos := (short_width_scales hs hPure hc₁ hA hRank).2
  have hx (q : ℕ) : Tendsto (fun i => ((q : ℝ) + 1) * (U i * H i)) atTop (𝓝 0) :=
    by simpa using hscale.const_mul ((q : ℝ) + 1)
  obtain ⟨q, hq, hqSmall⟩ := exists_slow_diagonal _ hx
  let R i := q i + 1
  have hRT : Tendsto R atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ _) hq
  obtain ⟨K, hK, hDist, hMin⟩ :=
    minimizing_width_exists hs hPure hδ.1.le R (fun i => Nat.succ_pos _) hRT
  let Δ i := |(K i : ℝ) - K₀ i|
  have hRlim : Tendsto (fun i => ((R i : ℝ) * (U i * H i)) * (U i * H i)) atTop (𝓝 0) := by
    have hq' : Tendsto (fun i => (R i : ℝ) * (U i * H i)) atTop (𝓝 0) := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using hqSmall
    simpa using hq'.mul hscale
  have hv : Tendsto (fun i => Δ i * (H i)^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hRlim (Eventually.of_forall fun i => ?_) ?_
    · exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · filter_upwards [hDist] with i hi
      calc
        _ ≤ ((R i : ℝ) * (U i)^2) * (H i)^2 :=
          mul_le_mul_of_nonneg_right hi.2 (sq_nonneg _)
        _ = _ := by ring
  have hvH : LittleO (fun i => (K i : ℝ) - K₀ i) (fun i => ((H i)^2)⁻¹) := by
    intro ε hε
    have he := hv.eventually (gt_mem_nhds hε)
    filter_upwards [he, hpos] with i hi hHi
    have hq := sq_pos_of_pos hHi.1
    rw [abs_of_pos (inv_pos.mpr hq), ← div_eq_mul_inv]
    exact (le_div_iff₀ hq).mpr hi.le
  have hK₀ : Tendsto K₀ atTop atTop := hA.1
  have hSmall : Tendsto (fun i => Δ i / (K₀ i : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hv (Eventually.of_forall fun i =>
      div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ?_
    filter_upwards [hpos, hK₀.eventually_ge_atTop 1] with i hi hKi
    have hk : 0 < (K₀ i : ℝ) := by exact_mod_cast (show 0 < K₀ i from hKi)
    have hP : 0 < (b₀ i).P := Real.sqrt_pos.2 hk
    have hPH : 1 / (b₀ i).P ≤ H i := by
      change 1 / (b₀ i).P ≤ (b₀ i).ell + 1 / (b₀ i).P
      linarith [hi.2.2]
    have hPow := pow_le_pow_left₀ (div_nonneg zero_le_one hP.le) hPH 2
    have hP2 : (b₀ i).P ^ 2 = (K₀ i : ℝ) := Real.sq_sqrt hk.le
    rw [div_pow, one_pow, hP2] at hPow
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hPow (abs_nonneg _)
  have hvK : LittleO (fun i => (K i : ℝ) - K₀ i) (fun i => K₀ i) := by
    intro ε hε
    have he := hSmall.eventually (gt_mem_nhds hε)
    filter_upwards [he, hK₀.eventually_ge_atTop 1] with i hi hk
    have hkR : (0 : ℝ) < K₀ i := by exact_mod_cast (show 0 < K₀ i from hk)
    rw [abs_of_pos hkR]
    exact (div_le_iff₀ hkR).mp hi.le
  have hRatio : Tendsto (fun i => (K i : ℝ) / K₀ i) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he := hSmall.eventually (gt_mem_nhds hε)
    filter_upwards [he, hK₀.eventually_ge_atTop 1] with i hi hk
    have hkR : (0 : ℝ) < K₀ i := by exact_mod_cast (show 0 < K₀ i from hk)
    rwa [Real.dist_eq, div_sub_one hkR.ne', abs_div, abs_of_pos hkR]
  obtain ⟨C, _, hchange⟩ := hChange c₁ hc₁
  have hNewClose := relClose_move s K₀ K hClose ((hchange s K₀ K hs hPure hK hA hvK).2 hv)
  exact ⟨K, hK, hNewClose, hRatio, hvH, hDist.mono fun _ hi => hi.1, hMin⟩

end Window
