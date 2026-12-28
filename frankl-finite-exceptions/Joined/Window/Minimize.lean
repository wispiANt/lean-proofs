module

public import Joined.Window.WidthChoice

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window

theorem shortWidth_pos (s : Sequence) {δ₀ : ℝ} (hδ : 0 ≤ δ₀) (K : ℕ → ℕ) (i : ℕ) :
    1 ≤ ShortWidth s δ₀ K i := by
  unfold ShortWidth
  exact_mod_cast (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ).1

theorem minimizing_width_exists {s : Sequence} (hs : s.Base) {K₀ : ℕ → ℕ}
    (hK₀ : PureWidths s K₀) {δ₀ : ℝ} (hδ : 0 ≤ δ₀)
    (R : ℕ → ℕ) (hRpos : ∀ i, 1 ≤ R i) (hR : Tendsto R atTop atTop) :
    ∃ K : ℕ → ℕ, PureWidths s K ∧
      (∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i ∧
        |(K i : ℝ) - K₀ i| ≤ (R i : ℝ) * (ShortWidth s δ₀ K₀ i)^2) ∧
      MinimalWidth s δ₀ K := by
  classical
  let a := s.params
  let S (i : ℕ) : Finset ℕ := (range ((a i).d + 1)).filter fun J =>
    width (a i) J < (a i).n ∧ |(J : ℝ) - K₀ i| ≤ ((R i : ℝ) * ShortWidth s δ₀ K₀ i)^2
  let w i J := ShortWidth s δ₀ (fun _ => J) i
  let D i := (R i : ℝ) * w i (K₀ i)
  have hDpos i : 0 < D i := mul_pos
    (by exact_mod_cast (hRpos i)) (zero_lt_one.trans_le (shortWidth_pos s hδ _ _))
  have hChoose i : ∃ J : ℕ, K₀ i ∈ S i →
      J ∈ S i ∧ w i J ≤ w i (K₀ i) ∧ |(J : ℝ) - K₀ i| ≤ D i * w i (K₀ i) ∧
        ∀ J' ∈ S i, w i J ≤ w i J' + |(J' : ℝ) - J| / D i := by
    by_cases hb : K₀ i ∈ S i
    · obtain ⟨J, hJ, hW, hNear, hMin⟩ := penalized_width_minimum (S i) hb (w i)
        (fun J _ => zero_le_one.trans (shortWidth_pos s hδ _ i)) (hDpos i)
      exact ⟨J, fun _ => ⟨hJ, hW, hNear, hMin⟩⟩
    · exact ⟨K₀ i, fun ho => (hb ho).elim⟩
  choose K hK using hChoose
  have hcenter : ∀ᶠ i in atTop, K₀ i ∈ S i := by
    filter_upwards [hK₀] with i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi.1), hi.2, by simp [sq_nonneg]⟩
  have hPure : PureWidths s K := by
    filter_upwards [hcenter] with i hi
    have hm := mem_filter.mp (hK i hi).1
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hm.1), hm.2.1⟩
  have hBounds : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i ∧
        |(K i : ℝ) - K₀ i| ≤ (R i : ℝ) * (ShortWidth s δ₀ K₀ i)^2 := by
    filter_upwards [hcenter] with i hi
    obtain ⟨_, hW, hNear, _⟩ := hK i hi
    exact ⟨hW, by simpa [D, w, ShortWidth, pow_two, mul_assoc] using hNear⟩
  refine ⟨K, hPure, hBounds, ?_⟩
  intro φ hφ C hC K' hP hmove ho
  have hφT := hφ.tendsto_atTop
  have hRC : Tendsto (fun i => (R (φ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hR.comp hφT)
  have hLarge := hRC.eventually_ge_atTop (4 * C + 2)
  have hSmall := ho (1 / 2) (by norm_num)
  have hf := hφT.eventually hcenter
  have hb := hφT.eventually hBounds
  have hforall : ∀ᶠ _i : ℕ in atTop, False := by
    filter_upwards [hLarge, hSmall, hf, hb, hP, hmove] with i hiR hiS hiF hiB hiP hiM
    let j := φ i
    let x := w j (K j)
    let y := w j (K₀ j)
    let z := w j (K' i)
    let r := (R j : ℝ)
    have hrpos : 0 < r := by change 0 < (R j : ℝ); exact_mod_cast (show 0 < R j from hRpos j)
    have hx : 0 < x := zero_lt_one.trans_le (shortWidth_pos s hδ _ _)
    have hy : 0 < y := zero_lt_one.trans_le (shortWidth_pos s hδ _ _)
    have hz : 0 ≤ z := Nat.cast_nonneg _
    have hxy : x ≤ y := hiB.1
    have hzSmall : z ≤ x / 2 := by
      change |z| ≤ (1 / 2 : ℝ) * |x| at hiS
      rw [abs_of_nonneg hz, abs_of_pos hx] at hiS
      linarith
    change 4 * C + 2 ≤ r at hiR
    change |(K' i : ℝ) - K j| ≤ C * x^2 at hiM
    have hTri := abs_sub_le (K' i : ℝ) (K j : ℝ) (K₀ j : ℝ)
    have hRroom : C + r ≤ r^2 := by
      nlinarith only [hiR, hC, mul_nonneg (show 0 ≤ r - 2 by linarith) hrpos.le]
    have hY : x^2 ≤ y^2 := pow_le_pow_left₀ hx.le hxy 2
    have houter : |(K' i : ℝ) - K₀ j| ≤ (r * y)^2 := by
      calc
        _ ≤ |(K' i : ℝ) - K j| + |(K j : ℝ) - K₀ j| := hTri
        _ ≤ C * x^2 + r * y^2 := add_le_add hiM hiB.2
        _ ≤ C * y^2 + r * y^2 :=
          add_le_add (mul_le_mul_of_nonneg_left hY hC.le) le_rfl
        _ = (C + r) * y^2 := by ring
        _ ≤ r^2 * y^2 := mul_le_mul_of_nonneg_right hRroom (sq_nonneg _)
        _ = _ := by ring
    have hK'in : K' i ∈ S j :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hiP.1), hiP.2, houter⟩
    have hMin := (hK j hiF).2.2.2 (K' i) hK'in
    change x ≤ z + |(K' i : ℝ) - K j| / (r * y) at hMin
    have hpen : |(K' i : ℝ) - K j| / (r * y) ≤ x / 4 := by
      have hr4 : 4 * C ≤ r := by linarith
      have hCX : 4 * C * x ≤ r * y := mul_le_mul hr4 hxy hx.le hrpos.le
      apply (div_le_iff₀ (mul_pos hrpos hy)).mpr
      have h := mul_le_mul_of_nonneg_right hCX hx.le
      nlinarith only [h, hiM]
    linarith
  exact hforall.exists.choose_spec

end Window
