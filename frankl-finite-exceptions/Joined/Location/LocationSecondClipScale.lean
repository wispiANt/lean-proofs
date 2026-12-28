module

public import Joined.Location.ClippingTailLimit
public import Joined.Location.EndBandScale
public import Joined.Location.LocationClipIntervals

@[expose] public section

namespace Window.Location

open Filter Asymptotics
open scoped Topology

noncomputable def locationSecondSpend (a : Parameters) : ℕ :=
  ⌊(a.t:ℝ)/4⌋₊

/-- The second clip can spend a fixed fraction of the available unused
labels. Its normalized spend is comparable to lambda. -/
theorem location_second_spend_scale {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ j in atTop, let a := s.params j
      let k := locationSecondSpend a
      0 < k ∧ k ≤ locationEndSteps a ε ∧ a.d ≤ a.r*a.d-k ∧
      a.lam/8 ≤ (k:ℝ)/a.r ∧ (k:ℝ)/a.r ≤ a.lam/4 := by
  filter_upwards [location_lam_eventually_above_two_thirds hCase,
    hs.2.1.eventually_ge_atTop 16] with j hl hr
  let a := s.params j
  let k := locationSecondSpend a
  have hr' : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 16).trans_le hr)
  have he : (a.t:ℝ) = a.lam*(a.r:ℝ) := by unfold Parameters.lam; field_simp
  have hT : (8:ℝ) ≤ a.t := by
    rw [he]
    have hR : (16:ℝ) ≤ a.r := by exact_mod_cast hr
    nlinarith only [mul_le_mul hl hR (by norm_num : (0:ℝ) ≤ 16) (show 0 ≤ a.lam by linarith only [hl])]
  have h₁ : (k:ℝ) ≤ (a.t:ℝ)/4 := Nat.floor_le (by positivity)
  have h₂ : (a.t:ℝ)/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (a.t:ℝ)/8 ≤ k := by linarith only [hT,h₂]
  have hK : k ≤ a.t := by exact_mod_cast (show (k:ℝ) ≤ a.t by linarith only [h₁,hT])
  have hn : a.n ≤ a.r*a.d := by
    have hu := (hs.1 j).2.2.1
    change 0 ≤ (a.r*a.d:ℤ)-(a.n:ℤ) at hu
    exact_mod_cast sub_nonneg.mp hu
  have hd : a.t+a.d ≤ a.n := (hs.1 j).1.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < k by linarith only [h₃,hT])
  · change k ≤ locationEndSteps a ε
    unfold k locationSecondSpend locationEndSteps
    apply Nat.floor_mono
    have hh : 3*ε ≤ (3/4:ℝ)*a.lam := by linarith only [hl,hε₁]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hh hr'.le]
  · change a.d ≤ a.r*a.d-k
    omega
  · apply (le_div_iff₀ hr').2
    exact h₃.trans_eq' (by rw [he]; ring)
  · apply (div_le_iff₀ hr').2
    exact h₁.trans_eq (by rw [he]; ring)

/-- The second end strips have growing rank mean and negligible
relative width in both location regimes. -/
theorem location_second_clipping_scale {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    let P i := (Split.pure (s.params i) (K i)).P
    let T i := (P i)^(1/4:ℝ)
    Tendsto T atTop atTop ∧ Tendsto (fun i => T i/((s.params i).d:ℝ)) atTop (𝓝 0) := by
  intro P T
  have hP := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hP' : Tendsto P atTop atTop := hP
  refine ⟨(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hP',?_⟩
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg
    (Real.rpow_nonneg (Real.sqrt_nonneg (K i:ℝ)) _) (Nat.cast_nonneg _)) ?_
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/4)).comp hP')
  filter_upwards [hLoc.1,hP'.eventually_gt_atTop 0] with i hi hp
  have hn : (K i:ℝ) ≤ (s.params i).d := by exact_mod_cast hi.1
  have hP₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hP₀ : 0 < (P i)^2 := by positivity
  change T i/((s.params i).d:ℝ) ≤ (P i)^(-(7/4:ℝ))
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _) hP₀ (hP₂.trans_le hn)).trans_eq ?_
  rw [← Real.rpow_natCast (P i) 2, ← Real.rpow_sub hp]
  norm_num

end Window.Location

namespace Window.Location

open Filter
open scoped Topology

/-- The benchmark objective is at most a fixed multiple of lambda/P
at every pure location width. -/
theorem location_benchmark_le_lambda_per_rank {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop, (s.params i).locationZ ≤ 3*(s.params i).lam/(Split.pure (s.params i) (K i)).P := by
  filter_upwards [hLoc.2.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    location_parameters_positive hs hCase,location_lam_eventually_above_two_thirds hCase,
    (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0,hLoc.1] with i hWidth hAB hL hK hLoc'
  let a := s.params i
  let A := a.locationA
  let B := a.locationB
  let x := a.locationX
  let P := (Split.pure a (K i)).P
  have hP : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hP₂ : P^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hn : (0:ℝ) < a.n := by exact_mod_cast (Nat.zero_lt_of_lt hLoc'.2)
  have hd : (0:ℝ) < a.d := by exact_mod_cast (hK.trans_le hLoc'.1)
  have hA : 0 < A := hAB.1
  have hB : 0 < B := hA.trans_le hAB.2
  have hx : 0 < x := div_pos hA (add_pos hA hB)
  have hWidth' : (width a (K i):ℝ) ≤ 2*(x*(a.n:ℝ)) := by
    have h : (width a (K i):ℝ)/(x*(a.n:ℝ)) < 2 := hWidth
    exact ((div_lt_iff₀ (mul_pos hx hn)).1 h).le
  have hW : (a.r:ℝ)*(K i:ℝ) ≤ (width a (K i):ℝ) := by
    unfold width
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) a.t]
  have hnL : (a.n:ℝ) ≤ (a.r:ℝ)*(a.d:ℝ) := by
    have hu := (hs.1 i).2.2.1
    change 0 ≤ (a.r*a.d:ℤ)-(a.n:ℤ) at hu
    exact_mod_cast sub_nonneg.mp hu
  have hKD : (K i:ℝ)/a.d ≤ 2*x := by
    have h := hW.trans (hWidth'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnL hx.le) (by norm_num : (0:ℝ) ≤ 2)))
    have h' : (a.r:ℝ)*(K i:ℝ) ≤ (a.r:ℝ)*(2*x*(a.d:ℝ)) := by
      nlinarith only [h]
    exact (div_le_iff₀ hd).2 (le_of_mul_le_mul_left h' hr)
  have hxB : B*x ≤ A := by
    change B*(A/(A+B)) ≤ A
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (add_pos hA hB)).2
    nlinarith only [sq_nonneg A]
  have hALam : A ≤ a.lam := by unfold A Parameters.locationA; linarith
  have hLamNN : 0 ≤ a.lam := hA.le.trans hALam
  have hZ : 0 ≤ a.locationZ := by unfold Parameters.locationZ; positivity
  have hZ₂ : a.locationZ^2 = 4*(A*B/(a.d:ℝ)) := by
    unfold Parameters.locationZ
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ A*B/(a.d:ℝ) by positivity)]
    ring
  change a.locationZ ≤ 3*a.lam/P
  apply (le_div_iff₀ hP).2
  apply (sq_le_sq₀ (mul_nonneg hZ hP.le) (mul_nonneg (by norm_num) hLamNN)).1
  rw [mul_pow,hZ₂,hP₂]
  calc
    _ = 4*A*B*((K i:ℝ)/a.d) := by ring
    _ ≤ 4*A*B*(2*x) := mul_le_mul_of_nonneg_left hKD (by positivity)
    _ ≤ 8*A^2 := by nlinarith only [mul_le_mul_of_nonneg_left hxB (show 0 ≤ 8*A by positivity)]
    _ ≤ (3*a.lam)^2 := by
      have h := mul_le_mul hALam hALam hA.le hLamNN
      nlinarith only [h,sq_nonneg a.lam]

end Window.Location
