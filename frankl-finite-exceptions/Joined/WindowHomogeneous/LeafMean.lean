module

public import Joined.WindowHomogeneous.LeafState

@[expose] public section

/-! The third moment of a leaf, and its mean at the clip of the tree against `leafCutoff`. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

variable {s : HomogeneousSequence} {ε R η δ z : ℝ} {i B : ℕ}

theorem gauss_poly {z : ℝ} (hz : 0 ≤ z) :
    3*z^2*(8*Real.exp (-(z-1)^2/144)) ≤ 48*Real.exp 146*Real.exp (-z) := by
  have h₁ : z^2 ≤ 2*Real.exp z := by have := Real.quadratic_le_exp_of_nonneg hz; nlinarith
  have h₂ : Real.exp (-(z-1)^2/144) ≤ Real.exp 146*Real.exp (-z)*Real.exp (-z) := by
    rw [← Real.exp_add,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (z-1-144)]
  calc 3*z^2*(8*Real.exp (-(z-1)^2/144)) ≤
        3*(2*Real.exp z)*(8*(Real.exp 146*Real.exp (-z)*Real.exp (-z))) := by gcongr
    _ = 48*Real.exp 146*Real.exp (-z)*(Real.exp z*Real.exp (-z)) := by ring
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem leaf_moment (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) {c : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)}
    (hc : ∀ i, IsLeaf s R η δ i (c i)) (i : ℕ) :
    ∫ z in (0:ℝ)..(((1:ℕ):ℝ)*clip s R i), 3*z^((3:ℝ)-1)*(c i).wide (s.d i) 1 z ≤
      48*Real.exp 146 := by
  have hH := t.four i
  have hsz := t.sizes hB i
  have e : ((1:ℕ):ℝ)*clip s R i = clip s R i := by push_cast; ring
  have hp (z : ℝ) : z^((3:ℝ)-1) = z^2 := by
    rw [show (3:ℝ)-1 = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp only [e,hp]
  have hw {z : ℝ} (hz : z ∈ Icc 0 (clip s R i)) :
      (c i).wide (s.d i) 1 z ≤ 8*Real.exp (-(z-1)^2/144) := by
    rcases le_total 1 z with h | h
    · have := leaf_tails (i := i) t hB hη hηδ hδ h hz.2
      unfold CoinTest.wide
      rw [(hc i).1,(hc i).1]; linarith
    · have h₁ := (c i).pass_le_one (t.win i) one_pos (by omega) (z := z)
        (by rw [e,abs_of_nonneg hz.1]; exact hz.2)
      have h₂ := (c i).pass_nonneg (t.win i) one_pos (z := -z)
        (by rw [e,abs_neg,abs_of_nonneg hz.1]; exact hz.2)
      have h₃ := Real.add_one_le_exp (-(z-1)^2/144)
      have h₄ : (z-1)^2 ≤ 1 := by nlinarith [hz.1]
      unfold CoinTest.wide; linarith
  have hE (z : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-z)) (Real.exp (-z)) z := by
    have := ((hasDerivAt_neg z).exp).neg
    rw [mul_neg,mul_one,neg_neg] at this
    exact this
  have hI : ∫ z in (0:ℝ)..clip s R i, 48*Real.exp 146*Real.exp (-z) ≤ 48*Real.exp 146 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hE z) ((by fun_prop : Continuous fun z : ℝ => Real.exp (-z)).intervalIntegrable _ _)]
    have h₁ := (Real.exp_pos (-clip s R i)).le
    have h₂ : 0 < Real.exp 146 := Real.exp_pos _
    simp only [neg_zero,Real.exp_zero]
    nlinarith
  refine le_trans (intervalIntegral.integral_mono_on (by linarith) ?_
    ((by fun_prop : Continuous fun z : ℝ => 48*Real.exp 146*Real.exp (-z)).intervalIntegrable _ _)
      fun z hz => ?_) hI
  · exact (((continuous_const.mul (continuous_pow 2)).mul
      ((c i).wide_continuous (s.d i) 1))).intervalIntegrable _ _
  · exact (mul_le_mul_of_nonneg_left (hw hz) (by positivity)).trans (gauss_poly hz.1)

/-- **The leaves are states** with third moments. -/
theorem leaf_state (hs : s.Valid ε) (hR : 0 < R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) {c : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)}
    (hc : ∀ i, IsLeaf s R η δ i (c i)) :
    FixedState s.N s.d s.coeff (clip s R) 1 3 (fun i => rowsPass s η δ i 1) c :=
  ⟨leaf_miss hs hR t hB hη hηδ hδ hc,48*Real.exp 146,
    Eventually.of_forall (leaf_moment t hB hη hηδ hδ hc)⟩

/-- Change of the clip in the mean of a function with small tails. -/
theorem clip_change {p : ℝ → ℝ} (hp : Continuous p) {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, 0 ≤ p z ∧ p z ≤ e ∧ 0 ≤ 1-p (-z) ∧ 1-p (-z) ≤ e) :
    |(-y+∫ z in (-y)..y, p z)-(-x+∫ z in (-x)..x, p z)| ≤ y*e := by
  have i (a b : ℝ) : IntervalIntegrable p volume a b := hp.intervalIntegrable _ _
  have h₁ : ∫ z in (-y)..y, p z = (∫ z in (-y)..(-x), p z)+(∫ z in (-x)..x, p z)+
      ∫ z in x..y, p z := by
    rw [intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _),
      intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _)]
  have h₂ : ∫ z in (-y)..(-x), p z = ∫ z in x..y, p (-z) := by
    rw [intervalIntegral.integral_comp_neg]
  have h₃ : ∫ z in x..y, (1-p (-z)) = (y-x)-∫ z in x..y, p (-z) := by
    have := intervalIntegral.integral_sub (μ := volume) (a := x) (b := y)
      (f := fun _ => (1:ℝ)) (g := fun z => p (-z)) (continuous_const.intervalIntegrable _ _)
      ((hp.comp continuous_neg).intervalIntegrable _ _)
    rw [this]; simp
  have b {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ z ∈ Icc x y, 0 ≤ g z ∧ g z ≤ e) :
      0 ≤ ∫ z in x..y, g z ∧ ∫ z in x..y, g z ≤ y*e := by
    have he : 0 ≤ e := (hb x ⟨le_rfl,hxy⟩).1.trans (hb x ⟨le_rfl,hxy⟩).2
    refine ⟨intervalIntegral.integral_nonneg hxy fun z hz => (hb z hz).1,?_⟩
    refine (intervalIntegral.integral_mono_on hxy (hg.intervalIntegrable _ _)
      (intervalIntegrable_const (c := e)) fun z hz => (hb z hz).2).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    nlinarith
  have b₁ := b hp fun z hz => ⟨(h z hz).1,(h z hz).2.1⟩
  have b₂ := b (continuous_const.sub (hp.comp continuous_neg)) (g := fun z => 1-p (-z))
    fun z hz => ⟨(h z hz).2.2.1,(h z hz).2.2.2⟩
  rw [h₃] at b₂
  rw [h₁,h₂]
  exact abs_le.mpr ⟨by linarith [b₁.1,b₂.2],by linarith [b₁.2,b₂.1]⟩

/-- **The mean of a leaf** is the cutoff mean of (16.1) up to `o(τ)`. -/
theorem leaf_clip_mean (hs : s.Valid ε) (hR : 36 ≤ R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) {c : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)}
    (hc : ∀ i, IsLeaf s R η δ i (c i)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in atTop, |(c i).mean (s.d i) 1 (((1:ℕ):ℝ)*clip s R i)-leafCutoff s η δ i| ≤
      κ*s.tau i := by
  have hsm : Tendsto (fun i => s.tau i*clip s R i) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ?_,fun a ha => ?_⟩
    · exact ha.trans_le (mul_nonneg (t.tau_pos i).le (by linarith [t.four i]))
    · filter_upwards [(tau_within hs).eventually (small_window (R := R) (γ := 32*a) (by linarith)
        (by positivity))] with i hi
      have := hi.1
      change clip s R i*s.tau i ≤ _ at this
      linarith
  filter_upwards [hsm.eventually (gt_mem_nhds (show 0 < κ/16 by linarith)),leafErr_small hs,
    (clip_top hs (show (0:ℝ) < 36 by norm_num)).eventually_ge_atTop 4] with i h₁ h₂ h₃
  haveI : NeZero (s.d i) := ⟨(t.good i).d_pos.ne'⟩
  have hsz := t.sizes hB i
  have hτ := t.tau_pos i
  have hτ₁ : s.tau i ≤ 1 := by linarith [t.quarter i]
  have T := leafRow_test (t.good i) hη hηδ hδ
  set x := clip s 36 i with hx
  set y := clip s R i with hy
  have hxy : x ≤ y := by
    rw [hx,hy]; unfold clip winR
    exact mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)
  have e : ((1:ℕ):ℝ)*y = y := by push_cast; ring
  set p := (c i).pass (s.d i) 1 with hp
  have hpc : Continuous p := (c i).pass_continuous _ _
  have he : Real.exp (-(x^2/288)) ≤ (s.tau i)^4 := by
    have h₄ := exp_winR (R := 36) (c := 1/288) hτ hτ₁
    have h₅ : -(x^2/288) = -(1/288*(winR 36 (s.tau i))^2) := by
      change -((winR 36 (s.tau i))^2/288) = _; ring
    rw [h₅,h₄,← Real.rpow_natCast (s.tau i) 4]
    refine Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ ?_
    norm_num
  have k₁ := clip_change hpc (x := x) (y := y) (e := 4*(s.tau i)^4) (by linarith) hxy
    fun z hz => by
      have hz₁ : 1 ≤ z := by linarith [hz.1]
      have ht := leaf_tails (i := i) t hB hη hηδ hδ hz₁ hz.2
      rw [← (hc i).1,← (hc i).1] at ht
      have h₄ : Real.exp (-(z-1)^2/144) ≤ (s.tau i)^4 := by
        refine le_trans (Real.exp_le_exp.mpr ?_) he
        have h₅ : (x-1)^2 ≤ (z-1)^2 := pow_le_pow_left₀ (by linarith) (by linarith [hz.1]) 2
        nlinarith
      have hz₂ : |z| ≤ ((1:ℕ):ℝ)*y := by rw [e,abs_of_nonneg (by linarith)]; exact hz.2
      refine ⟨(c i).pass_nonneg (t.win i) one_pos hz₂,ht.1.trans (by linarith),
        sub_nonneg.mpr ((c i).pass_le_one (t.win i) one_pos (by omega) (by rwa [abs_neg])),
        ht.2.trans (by linarith)⟩
  have k₂ : |(-x+∫ z in (-x)..x, p z)-leafCutoff s η δ i| ≤ 2*x*(4*(s.tau i)^4) := by
    have h₄ : leafCutoff s η δ i = -x+∫ z in (-x)..x,
        rowMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (rowRate (s.d i)) z (leafRow s η δ i) :=
      (cutoffMean_congr (d := s.d i) (m := s.N i-2*s.d i) (s.coeff i)
        (winR 36 (s.tau i)) (f := leafRow s η δ i) fun U hU => leafRow_eq hU).symm
    rw [h₄,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (hpc.intervalIntegrable _ _)
      ((rowMean_continuous (s.coeff i) _).intervalIntegrable _ _)]
    have h₅ := intervalIntegral.norm_integral_le_of_norm_le_const (a := -x) (b := x)
      (C := 4*(s.tau i)^4) (f := fun z => p z-rowMean (s.d i) (s.N i-2*s.d i) (s.coeff i)
        (rowRate (s.d i)) z (leafRow s η δ i)) fun z hz => by
          rw [uIoc_of_le (by linarith)] at hz
          rw [hp,(hc i).1,Real.norm_eq_abs]
          exact (rowE_compare (t.win i) hτ (t.d_large i) hsz.1 hsz.2
            ((abs_le.mpr ⟨hz.1.le,hz.2⟩).trans hxy) fun U =>
              abs_le.mpr ⟨by linarith [T.low U],T.high U⟩).trans h₂
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ x- -x)] at h₅
    linarith
  rw [e]
  have k₃ : (c i).mean (s.d i) 1 y = -y+∫ z in (-y)..y, p z := rfl
  rw [k₃]
  have k₄ := abs_add_le ((-y+∫ z in (-y)..y, p z)-(-x+∫ z in (-x)..x, p z))
    ((-x+∫ z in (-x)..x, p z)-leafCutoff s η δ i)
  rw [sub_add_sub_cancel] at k₄
  have k₅ : 2*x*(4*(s.tau i)^4) ≤ 2*y*(4*(s.tau i)^4) := by gcongr
  have k₆ : (s.tau i)^3 ≤ 1 := pow_le_one₀ hτ.le hτ₁
  calc _ ≤ 12*(s.tau i*y)*(s.tau i)^3 := by linarith
    _ ≤ 12*(κ/16)*(s.tau i)^3 := by gcongr
    _ ≤ κ*s.tau i := by
      have h₇ : (s.tau i)^3 ≤ s.tau i := by
        calc (s.tau i)^3 = s.tau i*(s.tau i)^2 := by ring
          _ ≤ s.tau i*1 := by gcongr; exact pow_le_one₀ hτ.le hτ₁
          _ = _ := mul_one _
      nlinarith

end
end WindowHomogeneous
