module

public import FixedProof.CentralSlackBound
public import FixedProof.RangeThreeIntegrality
public import FixedProof.Lemma44InRangeThree

@[expose] public section

open Finset

namespace Last

/-- The Gaussian rank-mean repair and the three explicit error
budgets of Proposition 60, isolated from the scalar curvature bound. -/
def RangeThreeSlackErrors (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ k H : ℝ, 0 < k ∧ 0 < H ∧
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
  ∀ δ ε : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 → 0 < ε →
    RangeThreeUniform r ξ (fun x m K _ cut =>
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let S : ℝ := transition r m x.d K x.F δ₀
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      x.h * S ^ 2 ≤ 1 →
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      let B := (r - 1) * L
      let e := (x.d : ℤ) - K
      let I := IU x.n m
      let O := OV x.n m
      let X := XT (U := I) (V := O) f.onOrders K e B L
      let Y := YT (U := I) (V := O) f.onOrders K e B L
      let T := co (U := I) (V := O) f.onOrders K e B L
      E2 I O (fun w v => if |lin c (X w v ∪ Y w v) / √(m : ℝ)| ≤ 1 then
        |(T w v : ℝ) - FF r I O f.onOrders K e B L (X w v) (Y w v)| else 0) ≤
          H * (-(curvedCutMeans cut f c).2 / k + ε))

set_option maxHeartbeats 1100000 in
/-- The zero-tilt comparison, the Lemma 44 lower bound and the finite
absolute-slack budget yield the vanishing-scale central estimate. -/
theorem range_three_central_slack_from_bounds {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (curve : RangeThreeCurvedComparison r ξ) (comp : RangeThreeSlackErrors r ξ) :
    RangeThreeCentralSlack r ξ := by
  obtain ⟨δc, κ, δc0, κ0, _, curved⟩ := curve
  obtain ⟨δl, δl0, lower⟩ := range_three_cutoff_lower hr hξ0 hξ1
  obtain ⟨M, δm, M0, δm0, second⟩ := range_three_cutoff_moments hr hξ0 hξ1 1
  obtain ⟨δb, δb0, k, H, k0, H0, budget⟩ := comp
  have rf : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have v0 : 0 < v r := v_pos rf
  obtain ⟨C, C0, cmp⟩ := curved (1 / 8) (by norm_num) le_rfl
  let δ₁ := min (min δc δl) (min δm δb)
  refine ⟨δ₁, lt_min (lt_min δc0 δl0) (lt_min δm0 δb0), ?_⟩
  intro δ₀ δ00 ds ε ε0
  have dl := ds.trans (min_le_left _ _)
  have dr := ds.trans (min_le_right _ _)
  let γ := ε * k * κ / (16 * H)
  let δ := min (1 / (8 * ((r : ℝ) - 1))) (γ / C)
  let β := min 1 (γ / (1 + M / v r))
  have γ0 : 0 < γ := by dsimp [γ]; positivity
  have r1 : 0 < (r : ℝ) - 1 := by linarith only [rf]
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have β0 : 0 < β := lt_min one_pos (by positivity)
  have band : 8 * ((r : ℝ) - 1) * δ ≤ 1 := by
    have p : δ * (8 * ((r : ℝ) - 1)) ≤ 1 :=
      (le_div_iff₀ (show 0 < 8 * ((r : ℝ) - 1) by positivity)).mp (min_le_left _ _ : δ ≤ _)
    rwa [mul_comm (8 * ((r : ℝ) - 1)) δ]
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  obtain ⟨Tc, yc, yc0, hc⟩ := cmp δ₀ δ00 (dl.trans (min_le_left _ _)) δ γ δ0 band γ0
  obtain ⟨Tl, yl, yl0, hl⟩ := lower δ₀ δ00 (dl.trans (min_le_right _ _)) γ γ0 δ δ0 band
  obtain ⟨Tm, ym, ym0, hm⟩ := second δ₀ δ00 (dr.trans (min_le_left _ _))
  obtain ⟨Tb, yb, yb0, hb⟩ := budget δ₀ δ00 (dr.trans (min_le_right _ _)) δ (ε / (2 * H)) δ0 band (by positivity)
  refine ⟨δ, β, δ0, band, β0, max (max Tc Tl) (max Tm Tb), min (min yc yl) (min ym yb),
    lt_min (lt_min yc0 yl0) (lt_min ym0 yb0), ?_⟩
  intro x K₀ m K η ht hlog hw hn hη cut L S c hscale cross f B e I O X Y T
  have htL := (le_max_left _ _).trans ht
  have htR := (le_max_right _ _).trans ht
  have hyL := hη.trans (min_le_left _ _)
  have hyR := hη.trans (min_le_right _ _)
  have scale1 : x.h * S ^ 2 ≤ 1 := hscale.trans (min_le_left _ _)
  have cl := hc x K₀ m K η ((le_max_left _ _).trans htL) hlog hw hn
    (hyL.trans (min_le_left _ _)) cut cross (fun _ => 0) (Or.inr rfl)
  have low := hl x K₀ m K η ((le_max_right _ _).trans htL) hlog hw hn
    (hyL.trans (min_le_right _ _)) cut cross
  have mm := (hm x K₀ m K η ((le_max_left _ _).trans htR) hlog hw hn
    (hyR.trans (min_le_left _ _)) cut δ δ0.le band4 cross).1
  have er := hb x K₀ m K η ((le_max_right _ _).trans htR) hlog hw hn
    (hyR.trans (min_le_right _ _)) cut scale1 cross
  have cl' : (curvedCutMeans cut f c).1 - κ * (curvedCutMeans cut f c).2 ≤
      C * δ + γ * (1 + x.h * S ^ 2) := by simpa only [zero_mul, sum_const_zero, mul_zero, zero_add, neg_zero] using cl
  have m2 : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) ≤ M * S ^ 2 := by
    simpa only [show (1 : ℕ) + 1 = 2 by decide, sq_abs] using mm
  have low' : -(M / v r * (x.h * S ^ 2) + γ * (1 + x.h * S ^ 2)) ≤ (curvedCutMeans cut f c).1 := by
    refine le_trans ?_ low
    have q := mul_le_mul_of_nonneg_left m2 (show 0 ≤ x.h / v r by have := x.h_pos; positivity)
    linarith only [q, show x.h / v r * (M * S ^ 2) = M / v r * (x.h * S ^ 2) by ring]
  have δsmall : C * δ ≤ γ := by
    have b : δ * C ≤ γ := (le_div_iff₀ C0).mp (min_le_right _ _ : δ ≤ γ / C)
    rwa [mul_comm C δ]
  have βsmall : M / v r * (x.h * S ^ 2) ≤ γ := by
    have b := (le_div_iff₀ (show 0 < 1 + M / v r by positivity)).mp (hscale.trans (min_le_right _ _))
    have hS0 := mul_nonneg x.h_pos.le (sq_nonneg S)
    nlinarith only [b, hS0]
  have gamma : γ * (1 + x.h * S ^ 2) ≤ 2 * γ := by nlinarith only [mul_le_mul_of_nonneg_left scale1 γ0.le]
  have mn : -(curvedCutMeans cut f c).2 ≤ 6 * γ / κ := by
    apply (le_div_iff₀ κ0).mpr
    linarith only [cl', low', δsmall, βsmall, gamma]
  have q := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right mn k0.le)
    (le_rfl : ε / (2 * H) ≤ ε / (2 * H))) H0.le
  refine er.trans (q.trans ?_)
  dsimp only [γ]
  have eq : H * ((6 * (ε * k * κ / (16 * H)) / κ) / k + ε / (2 * H)) = (7 / 8 : ℝ) * ε := by
    field_simp [k0.ne', κ0.ne', H0.ne'] <;> ring
  rw [eq]
  linarith only [ε0]

end Last
