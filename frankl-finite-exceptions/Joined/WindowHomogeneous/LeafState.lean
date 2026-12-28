module

public import Joined.WindowHomogeneous.Tame

@[expose] public section

/-! **The leaves of the tree of 18.7.** The leaf test is a state of size one with third moments, it
fails at `-H/2` with probability `O(τ⁴)`, and its mean is the cutoff mean of (16.1). -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

variable {s : HomogeneousSequence} {ε R η δ z : ℝ} {i B : ℕ}

theorem Tame.sizes (t : Tame s R B) (hB : 2 ≤ B) (i : ℕ) :
    5*s.d i ≤ 3*s.N i ∧ 2*s.d i ≤ s.N i := by
  have h₁ := t.rows i
  constructor
  · calc 5*s.d i ≤ 3*s.r i*s.d i := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by simp only [HomogeneousSequence.N]; ring
  · exact Nat.mul_le_mul_right _ (by omega : 2 ≤ s.r i)

/-- The leaf coin, with its two values on the pool of a row. -/
def IsLeaf (s : HomogeneousSequence) (R η δ : ℝ) (i : ℕ)
    (c : CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)) : Prop :=
  (∀ z, c.pass (s.d i) 1 z = rowE (s.N i) (s.d i) (s.coeff i) z (leafRow s η δ i)) ∧
    ∀ z, c.miss (s.d i) 1 z = rowE (s.N i) (s.d i) (s.coeff i) z
      fun U => |leafRow s η δ i U-thresholdTest (s.coeff i) U|

theorem exists_leaf (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1)
    (i : ℕ) : ∃ c, IsLeaf s R η δ i c := by
  classical
  obtain ⟨c,hc⟩ := leaf_coin (t.good i) hη hηδ hδ
  have hz := t.sizes hB i
  refine ⟨c,fun z => ?_,fun z => ?_⟩
  · rw [c.pass_row]
    exact rowE_congr (t.d_large i) hz.1 hz.2 fun U hU => (hc U True hU).1
  · rw [c.miss_row]
    refine rowE_congr (t.d_large i) hz.1 hz.2 fun U hU => ?_
    exact (hc U (0 ≤ ∑ x ∈ U, s.coeff i x) hU).2

theorem rowE_one {N d : ℕ} {v : Fin N → ℝ} (hd : 200 ≤ d) (hsz : 5*d ≤ 3*N) (hN : 2*d ≤ N) :
    rowE N d v z (fun _ => 1) = 1 := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nonempty (RowPos d (N-2*d) ≃ Fin N) := ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  rw [rowE_row hd hsz _ hN]
  exact rowMean_const v _ z (by rw [nodeRate_floor]; omega) 1

theorem rowE_sub {N d : ℕ} {v : Fin N → ℝ} (f g : Finset (Fin N) → ℝ) :
    rowE N d v z (fun U => f U-g U) = rowE N d v z f-rowE N d v z g := pool_sub _ _ f g

/-- Both tails of the cutoff of a leaf. -/
theorem leaf_tails (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1)
    (h₁ : 1 ≤ z) (h₂ : z ≤ clip s R i) :
    rowE (s.N i) (s.d i) (s.coeff i) z (leafRow s η δ i) ≤ 4*Real.exp (-(z-1)^2/144) ∧
      1-rowE (s.N i) (s.d i) (s.coeff i) (-z) (leafRow s η δ i) ≤ 4*Real.exp (-(z-1)^2/144) := by
  classical
  have T := leafRow_test (t.good i) hη hηδ hδ
  have hsz := t.sizes hB i
  have hz : |z| ≤ clip s R i := by rwa [abs_of_nonneg (by linarith)]
  have tail {w : ℝ} (hw : |w| ≤ clip s R i) :
      rowE (s.N i) (s.d i) (s.coeff i) w
        (fun S => if z-1 ≤ |(∑ x ∈ S, s.coeff i x)+w| then 1 else 0) ≤
          4*Real.exp (-(z-1)^2/144) := by
    have := score_tail (n := 1) (z := w) (y := z-1) (t.win i) (t.good i).scores.2.1 (t.many i)
      one_pos (by omega) (t.deep i) (by simpa using hw) (by linarith)
      (by have := t.four i; push_cast; linarith)
    rw [rowE_prob] at this
    simpa using this
  constructor
  · refine (rowE_mono (t.win i) hz fun U => ?_).trans (tail hz)
    split_ifs with k
    · exact T.high U
    · have hV : ∑ x ∈ U, s.coeff i x < -1 := by
        by_contra! k'
        exact k ((by linarith : z-1 ≤ _).trans (le_abs_self _))
      rw [T.off U (by rw [abs_of_neg (by linarith)]; linarith)]
      unfold thresholdTest
      rw [if_neg (by linarith)]
  · have hz' : |-z| ≤ clip s R i := by rwa [abs_neg]
    have key (U : Finset (Fin (s.N i))) : 1-leafRow s η δ i U ≤
        if z-1 ≤ |(∑ x ∈ U, s.coeff i x)+-z| then 1 else 0 := by
      split_ifs with k
      · linarith [T.low U]
      · have hV : 1 < ∑ x ∈ U, s.coeff i x := by
          by_contra! k'
          exact k ((by linarith : z-1 ≤ _).trans (neg_le_abs _))
        rw [T.off U (hV.trans_le (le_abs_self _))]
        unfold thresholdTest
        rw [if_pos (by linarith)]; norm_num
    have k₁ := (rowE_mono (d := s.d i) (t.win i) hz' key).trans (tail hz')
    rw [rowE_sub,rowE_one (t.d_large i) hsz.1 hsz.2] at k₁
    exact k₁

/-- The rate error is `O(τ⁴)`. -/
theorem leafErr_small (hs : s.Valid ε) : ∀ᶠ i in atTop, leafErr (s.d i) ≤ 4*(s.tau i)^4 := by
  have hd : Tendsto (fun i => (s.d i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  have e {b : ℝ} (hb : 0 < b) :
      Tendsto (fun i => (s.d i:ℝ)^(2:ℝ)*Real.exp (-b*s.d i)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hd
  have h₂ := (e (show (0:ℝ) < 1/480 by norm_num)).add (e (show (0:ℝ) < 1/120 by norm_num))
  rw [add_zero] at h₂
  filter_upwards [h₂.eventually (ge_mem_nhds zero_lt_one),eventually_scores hs] with i hi hS
  haveI : NeZero (s.d i) := ⟨by have := hS.2.large; omega⟩
  have h₃ : (s.d i:ℝ)^2*leafErr (s.d i) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hi
    simp only [Real.rpow_two]
    unfold leafErr nodeRate rowRate
    rw [mul_add]; congr 3 <;> congr 1 <;> push_cast <;> ring
  have h₄ := one_div_le hS.2
  have h₅ : 0 ≤ leafErr (s.d i) := by unfold leafErr; positivity
  have h₆ : 1 ≤ 4*(s.d i:ℝ)^2*(s.tau i)^4 := by
    have := mul_le_mul h₄ h₄ zero_le_one (by positivity)
    nlinarith
  calc leafErr (s.d i) ≤ (4*(s.d i:ℝ)^2*(s.tau i)^4)*leafErr (s.d i) :=
        le_mul_of_one_le_left h₅ h₆
    _ = 4*(s.tau i)^4*((s.d i:ℝ)^2*leafErr (s.d i)) := by ring
    _ ≤ 4*(s.tau i)^4*1 := by gcongr
    _ = _ := by ring

/-- The leaf fails at `-H/2` with probability `O(τ⁴)`. -/
theorem leaf_fail (hs : s.Valid ε) (hR : 96 ≤ R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) {c : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)}
    (hc : ∀ i, IsLeaf s R η δ i (c i)) : FailSmall s.d s.tau (clip s R) 1 c := by
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [(clip_ok hs hR).exp] with i hi
  have h₄ := t.four i
  have h₁ := (leaf_tails (z := clip s R i/2) (i := i) t hB hη hηδ hδ (by linarith)
    (by linarith)).2
  rw [(hc i).1]
  have e : -(((1:ℕ):ℝ)*clip s R i)/2 = -(clip s R i/2) := by push_cast; ring
  rw [e]
  refine h₁.trans ?_
  have : Real.exp (-(clip s R i/2-1)^2/144) ≤ Real.exp (-((clip s R i)^2/2304)) := by
    refine Real.exp_le_exp.mpr ?_
    have : (clip s R i/4)^2 ≤ (clip s R i/2-1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  linarith

/-- The leaf reads the sign of the score in the limit. -/
theorem leaf_miss (hs : s.Valid ε) (hR : 0 < R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) {c : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)}
    (hc : ∀ i, IsLeaf s R η δ i (c i)) (z : ℝ) :
    Tendsto (fun i => (c i).miss (s.d i) 1 z) atTop (𝓝 0) := by
  obtain ⟨C,hC,key⟩ := root_decay R
  refine tendsto_order.2 ⟨fun a ha => ?_,fun κ hκ => ?_⟩
  · filter_upwards [(clip_top hs hR).eventually_ge_atTop |z|] with i hi
    refine ha.trans_le ?_
    rw [(hc i).2]
    have := rowE_mono (N := s.N i) (d := s.d i) (v := s.coeff i) (t.win i) hi
      (f := fun _ => 0*1) (g := fun U => |leafRow s η δ i U-thresholdTest (s.coeff i) U|)
      fun U => by simp
    refine le_trans (le_of_eq ?_) this
    simp [rowE,tiltedPoolExpect,poolExpect]
  have hκ₁ : 0 < κ/(4*C) := by positivity
  have e₀ : Tendsto (fun i => 4*(s.tau i)^4) atTop (𝓝 0) := by
    have := (hs.2.2.2.1.pow 4).const_mul (4:ℝ)
    simpa using this
  filter_upwards [(clip_top hs hR).eventually_ge_atTop |z|,eventually_scores hs,
    (tau_within hs).eventually key,error_tendsto hs hη (hη.trans_le hηδ) hκ₁,leafErr_small hs,
    e₀.eventually (gt_mem_nhds (show 0 < κ/4 by linarith))] with i hi hS hk hr he he'
  haveI : NeZero (s.d i) := ⟨(t.good i).d_pos.ne'⟩
  haveI := hS.2.nonempty
  have hsz := t.sizes hB i
  have T := leafRow_test (t.good i) hη hηδ hδ
  set e := fun U => leafRow s η δ i U-thresholdTest (s.coeff i) U with he₀
  have hb (U : Finset (Fin (s.N i))) : |e U| ≤ 1 := by
    have h₁ := T.low U; have h₂ := T.high U
    have h₃ := threshold_bounds (s.coeff i) U
    exact abs_le.mpr ⟨by simp only [he₀]; linarith,by simp only [he₀]; linarith⟩
  have k₁ := hk hS.2 z hi e hb fun U hU => by simp only [he₀]; rw [T.off U hU,sub_self]
  have k₂ : Real.sqrt (rowMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (rowRate (s.d i)) z
      fun U => (e U)^2) ≤ κ/4 := by
    have h₁ : Real.exp (-(1/32)*z^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have h₂ : 0 ≤ root (s.d i) (s.N i-2*s.d i) e := root_nonneg e
    calc _ ≤ (1+|z|)*_ := le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [abs_nonneg z])
      _ ≤ _ := k₁
      _ ≤ C*1*(κ/(4*C)) := by gcongr; exact hr
      _ = κ/4 := by field_simp
  have k₃ := (Real.sqrt_le_left (by linarith)).mp k₂
  have hw := (t.win i)
  have hcl : 8*(|-z*s.d i/rowRate (s.d i)| *s.tau i) ≤ 1 := by
    rw [rowRate_drift]
    have : |z| *s.tau i ≤ clip s R i*s.tau i :=
      mul_le_mul_of_nonneg_right hi (t.tau_pos i).le
    have := hw.small
    nlinarith
  have k₄ : rowMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (rowRate (s.d i)) z (fun U => |e U|) ≤
      κ/4+κ/4 := by
    have h₁ : rowMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (rowRate (s.d i)) z (fun U => |e U|) ≤
        rowMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (rowRate (s.d i)) z
          (fun U => κ/4+(4/κ)*(e U)^2) := by
      refine rowMean_mono hw.bound rowRate_pos.le rowRate_floor.le hcl fun U => ?_
      have : 0 ≤ (4/κ)*(|e U|-κ/4)^2+|e U| := by positivity
      rw [← sq_abs (e U)]
      have h₂ : (4/κ)*(|e U|-κ/4)^2 = (4/κ)*|e U|^2-2*|e U|+κ/4 := by field_simp; ring
      linarith
    rw [rowMean_add _ _ _ rowRate_floor.le,rowMean_const _ _ _ rowRate_floor.le,
      rowMean_mul _ _ _ rowRate_floor.le] at h₁
    refine h₁.trans (add_le_add le_rfl ?_)
    calc _ ≤ (4/κ)*(κ/4)^2 := mul_le_mul_of_nonneg_left k₃ (by positivity)
      _ = _ := by field_simp
  have k₅ := (abs_le.mp (rowE_compare hw (t.tau_pos i) (t.d_large i) hsz.1 hsz.2 hi
    (f := fun U => |e U|) fun U => by rw [abs_abs]; exact hb U)).2
  rw [(hc i).2]
  change rowE _ _ _ z (fun U => |e U|) < κ
  linarith

end
end WindowHomogeneous
