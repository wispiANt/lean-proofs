module

public import FixedProof.Critical.Ratio
public import FixedProof.Critical.Dominant
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! One row: the solution `Z τ` of `p F(Z) + q F(Z - τ) = c` as the drop `τ` runs from `d` to 1, with its
derivative and the bound of the derivative by a share. -/
open Set Filter
open scoped Topology
namespace Critical
noncomputable section
variable {q M z w d : ℝ}

theorem cdf_cont (hq : 0 < q) (hq1 : q < 1) : ContinuousOn (cdf q M) (Ioo (-1) M) := fun _ hx =>
  (cdf_diff hq hq1 hx.1 hx.2).continuousAt.continuousWithinAt

/-- The parent radius `w` lies in `(0, z+1-d]` and above `z`. -/
theorem parent (hq : 0 < q) (hq1 : q < 1) (hz : 0 ≤ z) (hd0 : 0 ≤ d) (hd : d < 1) (hM : z+1 < M)
    (hw : -1 < w) (hwM : w < M+1) (he : cdf q (M+1) w = (1-q)*cdf q M z + q*cdf q M (z-d)) :
    0 < w ∧ z ≤ w ∧ w ≤ z+1-d := by
  have hp : 0 < 1-q := by linarith
  have m1 := cdf_strict (M := M) hq hq1
  have m2 := cdf_strict (M := M+1) hq hq1
  have c0 := cdf_pos hq hq1 (show -1 < z-d by linarith) (show z-d < M by linarith)
  have low : cdf q (M+1) z ≤ cdf q (M+1) w ∧ (z = 0 → cdf q (M+1) z < cdf q (M+1) w) := by
    rcases hz.eq_or_lt with rfl | hz0
    · have : cdf q (M+1) 0 = (1-q)*cdf q M 0 := by
        rw [cdf_zero hq1 (by linarith), cdf_zero hq1 (by linarith), Real.rpow_add_one hp.ne', mul_comm]
      have h : cdf q (M+1) 0 < cdf q (M+1) w := by rw [this,he]; have := mul_pos hq c0; linarith
      exact ⟨h.le,fun _ => h⟩
    · refine ⟨?_,fun h => absurd h hz0.ne'⟩
      rw [cdf_pascal hq hq1 hz0 (by linarith), he]
      have := m1.monotoneOn (show z-1 ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩)
        (show z-d ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩) (by linarith)
      gcongr
  have high : cdf q (M+1) w ≤ cdf q (M+1) (z+1-d) := by
    rw [cdf_pascal hq hq1 (x := z+1-d) (by linarith) (by linarith), he, show z+1-d-1 = z-d by ring]
    have := m1.monotoneOn (show z ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩)
      (show z+1-d ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩) (by linarith)
    gcongr
  have wI : w ∈ Ioo (-1) (M+1) := ⟨hw,hwM⟩
  have zI : z ∈ Ioo (-1) (M+1) := ⟨by linarith,by linarith⟩
  have h1 := (m2.le_iff_le zI wI).mp low.1
  refine ⟨?_,h1,(m2.le_iff_le wI ⟨by linarith,by linarith⟩).mp high⟩
  rcases hz.eq_or_lt with h | h
  · subst h; exact (m2.lt_iff_lt zI wI).mp (low.2 rfl)
  · linarith

/-- `Z` solves the equation with drop `τ` for all `τ ∈ [d, 1]`. -/
structure IsPath (q M d c : ℝ) (Z : ℝ → ℝ) : Prop where
  low : ∀ τ ∈ Icc d 1, -1 < Z τ - τ
  high : ∀ τ ∈ Icc d 1, Z τ < M
  eq : ∀ τ ∈ Icc d 1, (1-q)*cdf q M (Z τ) + q*cdf q M (Z τ - τ) = c

theorem path_exists (hq : 0 < q) (hq1 : q < 1) (hz : 0 ≤ z) (hd0 : 0 ≤ d) (hd : d < 1) (hM : z+1 < M)
    (hw : -1 < w) (hwM : w < M+1) (he : cdf q (M+1) w = (1-q)*cdf q M z + q*cdf q M (z-d)) :
    ∃ Z, IsPath q M d ((1-q)*cdf q M z + q*cdf q M (z-d)) Z ∧ Z d = z ∧ Z 1 = w := by
  have hp : 0 < 1-q := by linarith
  obtain ⟨w0,zw,wz⟩ := parent hq hq1 hz hd0 hd hM hw hwM he
  have m1 := cdf_strict (M := M) hq hq1
  rw [← he]
  have hwM' : w < M := by linarith
  have pas := cdf_pascal hq hq1 w0 hwM'
  have ex (τ : ℝ) : ∃ x, τ ∈ Icc d 1 → x ∈ Icc (w-1+τ) w ∧ (1-q)*cdf q M x + q*cdf q M (x-τ) = cdf q (M+1) w := by
    by_cases ht : τ ∈ Icc d 1
    swap
    · exact ⟨0,fun h => absurd h ht⟩
    have ht0 := hd0.trans ht.1
    have ht1 := ht.2
    have cont : ContinuousOn (fun x => (1-q)*cdf q M x + q*cdf q M (x-τ)) (Icc (w-1+τ) w) := by
      refine (continuousOn_const.mul ((cdf_cont hq hq1).mono fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)).add
        (continuousOn_const.mul ((cdf_cont hq hq1).comp (by fun_prop) fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩))
    obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc (by linarith) cont (show cdf q (M+1) w ∈ _ from by
      constructor
      · rw [pas, show w-1+τ-τ = w-1 by ring]
        have := m1.monotoneOn (show w-1+τ ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩)
          (show w ∈ Ioo (-1) M from ⟨by linarith,hwM'⟩) (by linarith)
        gcongr
      · rw [pas]
        have := m1.monotoneOn (show w-1 ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩)
          (show w-τ ∈ Ioo (-1) M from ⟨by linarith,by linarith⟩) (by linarith)
        gcongr)
    exact ⟨x,fun _ => ⟨hx,hxe⟩⟩
  choose Z hZ using ex
  refine ⟨Z,⟨fun τ ht => by have := (hZ τ ht).1.1; linarith,fun τ ht => by have := (hZ τ ht).1.2; linarith,fun τ ht => (hZ τ ht).2⟩,?_,?_⟩
  · have hdI : d ∈ Icc d 1 := ⟨le_rfl,hd.le⟩
    obtain ⟨h1,h2⟩ := hZ d hdI
    rw [he] at h2
    have a1 : Z d ∈ Ioo (-1) M := ⟨by linarith [h1.1],by linarith [h1.2]⟩
    have a2 : Z d - d ∈ Ioo (-1) M := ⟨by linarith [h1.1],by linarith [h1.2]⟩
    have a3 : z ∈ Ioo (-1) M := ⟨by linarith,by linarith⟩
    have a4 : z-d ∈ Ioo (-1) M := ⟨by linarith,by linarith⟩
    rcases lt_trichotomy (Z d) z with h | h | h
    · have := mul_lt_mul_of_pos_left (m1 a1 a3 h) hp
      have := mul_lt_mul_of_pos_left (m1 a2 a4 (by linarith)) hq
      linarith
    · exact h
    · have := mul_lt_mul_of_pos_left (m1 a3 a1 h) hp
      have := mul_lt_mul_of_pos_left (m1 a4 a2 (by linarith)) hq
      linarith
  · obtain ⟨h1,_⟩ := hZ 1 ⟨hd.le,le_rfl⟩
    exact le_antisymm h1.2 (by linarith [h1.1])

theorem IsPath.mono (hq : 0 < q) (hq1 : q < 1) (hd0 : 0 ≤ d) {c : ℝ} {Z : ℝ → ℝ} (h : IsPath q M d c Z)
    {σ τ : ℝ} (hσ : σ ∈ Icc d 1) (hτ : τ ∈ Icc d 1) (le : σ ≤ τ) : Z σ ≤ Z τ ∧ Z τ - Z σ ≤ τ - σ := by
  have hp : 0 < 1-q := by linarith
  have m1 := cdf_strict (M := M) hq hq1
  have I (τ) (ht : τ ∈ Icc d 1) : Z τ ∈ Ioo (-1) M ∧ Z τ - τ ∈ Ioo (-1) M := by
    have := h.low τ ht; have := h.high τ ht; have := hd0.trans ht.1
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have e := (h.eq σ hσ).trans (h.eq τ hτ).symm
  constructor
  · by_contra! hh
    have := mul_lt_mul_of_pos_left (m1 (I τ hτ).1 (I σ hσ).1 hh) hp
    have := mul_lt_mul_of_pos_left (m1 (I τ hτ).2 (I σ hσ).2 (by linarith)) hq
    linarith
  · by_contra! hh
    have := mul_lt_mul_of_pos_left (m1 (I σ hσ).1 (I τ hτ).1 (by linarith)) hp
    have := mul_lt_mul_of_pos_left (m1 (I σ hσ).2 (I τ hτ).2 (by linarith)) hq
    linarith

theorem IsPath.cont (hq : 0 < q) (hq1 : q < 1) (hd0 : 0 ≤ d) {c : ℝ} {Z : ℝ → ℝ} (h : IsPath q M d c Z) :
    ContinuousOn Z (Icc d 1) := by
  have : LipschitzOnWith 1 Z (Icc d 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with hle | hle
    · have := h.mono hq hq1 hd0 hx hy hle
      rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this.2
    · have := h.mono hq hq1 hd0 hy hx hle
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this.2
  exact this.continuousOn

theorem IsPath.deriv (hq : 0 < q) (hq1 : q < 1) (hd0 : 0 ≤ d) {c : ℝ} {Z : ℝ → ℝ} (h : IsPath q M d c Z)
    {τ : ℝ} (ht : τ ∈ Ico d 1) :
    HasDerivWithinAt Z (q*rate q M (Z τ - τ) / ((1-q)*rate q M (Z τ) + q*rate q M (Z τ - τ))) (Ici τ) τ := by
  have hp : 0 < 1-q := by linarith
  have ht' : τ ∈ Icc d 1 := ⟨ht.1,ht.2.le⟩
  have t0 := hd0.trans ht.1
  have l := h.low τ ht'
  have u := h.high τ ht'
  have d1 := hasRate hq hq1 (show -1 < Z τ by linarith) u
  have d2 := hasRate hq hq1 l (show Z τ - τ < M by linarith)
  have r1 := rate_pos hq hq1 (show -1 < Z τ by linarith) u
  have r2 := rate_pos hq hq1 l (show Z τ - τ < M by linarith)
  have cz : Tendsto Z (𝓝[Ioi τ] τ) (𝓝 (Z τ)) := by
    refine ((h.cont hq hq1 hd0) τ ht').tendsto.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT ht.2]
    exact nhdsWithin_mono _ fun x hx => ⟨ht.1.trans hx.1.le,hx.2⟩
  have idt : Tendsto (fun σ : ℝ => σ) (𝓝[Ioi τ] τ) (𝓝 τ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have s1 : Tendsto (fun σ => dslope (cdf q M) (Z τ) (Z σ)) (𝓝[Ioi τ] τ) (𝓝 (rate q M (Z τ))) := by
    have := (continuousAt_dslope_same.mpr d1.differentiableAt).tendsto.comp cz
    rwa [dslope_same] at this
  have s2 : Tendsto (fun σ => dslope (cdf q M) (Z τ - τ) (Z σ - σ)) (𝓝[Ioi τ] τ) (𝓝 (rate q M (Z τ - τ))) := by
    have := (continuousAt_dslope_same.mpr d2.differentiableAt).tendsto.comp (cz.sub idt)
    rwa [dslope_same] at this
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have den := (s1.const_mul (1-q)).add (s2.const_mul q)
  have dpos : 0 < (1-q)*rate q M (Z τ) + q*rate q M (Z τ - τ) := by positivity
  refine ((s2.const_mul q).div den dpos.ne').congr' ?_
  filter_upwards [den.eventually (lt_mem_nhds dpos), Ioc_mem_nhdsGT ht.2] with σ hσ hI
  have e := (h.eq σ ⟨ht.1.trans hI.1.le,hI.2⟩).trans (h.eq τ ht').symm
  have a1 := sub_smul_dslope (cdf q M) (Z τ) (Z σ)
  have a2 := sub_smul_dslope (cdf q M) (Z τ - τ) (Z σ - σ)
  rw [smul_eq_mul] at a1 a2
  have hne : σ - τ ≠ 0 := by linarith [hI.1] |> fun h : 0 < σ - τ => h.ne'
  rw [slope_def_field, eq_comm, Pi.div_apply, div_eq_div_iff hne hσ.ne']
  linear_combination (1-q)*a1 + q*a2 + e

/-- The derivative is at most the share of `N = z + 1 + 2(1-τ)/3` in `M + 2/3`. -/
theorem slope_le {r τ : ℝ} (hr : 2 ≤ r) (hqr : q = 1/r) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hz : 0 ≤ z) (hz1 : -1 < z-τ)
    (hzM : z + 1 < M) :
    q*rate q M (z-τ) / ((1-q)*rate q M z + q*rate q M (z-τ)) ≤
      share (r-1) τ ((z+(5/3-2/3*τ))/(M+2/3)) := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < q := by rw [hqr]; positivity
  have hq1 : q < 1 := by rw [hqr, div_lt_one hr0]; linarith
  have hp : 0 < 1-q := by linarith
  have hL : 0 < r-1 := by linarith
  have pL : 1-q = (r-1)*q := by rw [hqr]; field_simp
  have hN : 0 < z+(5/3-2/3*τ) := by linarith
  have hS : 0 < M+2/3 := by linarith
  have hB : 0 < M-z-1+2/3*τ := by linarith
  have R := ratio_bound hq hq1 h0 h1 hz hz1 (show z+1-τ < M by linarith)
  have r1 := rate_pos hq hq1 (show -1 < z by linarith) (show z < M by linarith)
  have r2 := rate_pos hq hq1 hz1 (show z-τ < M by linarith)
  rw [pL, show (r-1)*q*(z+1+2/3*(1-τ)) = q*((r-1)*(z+(5/3-2/3*τ))) by ring,
    Real.mul_rpow hq.le (by linarith), Real.mul_rpow hq.le (by positivity), Real.mul_rpow hL.le hN.le] at R
  have Q := Real.rpow_pos_of_pos hq τ
  have R' : (M-z-1+2/3*τ)^τ * rate q M (z-τ) ≤ (r-1)^τ*(z+(5/3-2/3*τ))^τ * rate q M z := by
    have : (M-z-1+2/3*τ)^τ ≤ (M-z+τ-1)^τ := Real.rpow_le_rpow hB.le (by linarith) h0
    refine (mul_le_mul_of_nonneg_right this r2.le).trans (le_of_mul_le_mul_left ?_ Q)
    linarith
  have e : 1 - (z+(5/3-2/3*τ))/(M+2/3) = (M-z-1+2/3*τ)/(M+2/3) := by
    rw [eq_div_iff hS.ne', sub_mul, div_mul_cancel₀ _ hS.ne']; ring
  unfold share
  rw [e, Real.div_rpow hN.le hS.le, Real.div_rpow hB.le hS.le]
  have P1 := Real.rpow_pos_of_pos hN τ
  have P2 := Real.rpow_pos_of_pos hB τ
  have P3 := Real.rpow_pos_of_pos hS τ
  have P4 := Real.rpow_pos_of_pos hL (1-τ)
  have P5 := Real.rpow_pos_of_pos hL τ
  have LL : (r-1)^(1-τ)*(r-1)^τ = r-1 := by rw [← Real.rpow_add hL]; simp
  have e2 : (z+(5/3-2/3*τ))^τ/(M+2/3)^τ / ((z+(5/3-2/3*τ))^τ/(M+2/3)^τ + (r-1)^(1-τ)*((M-z-1+2/3*τ)^τ/(M+2/3)^τ)) =
      (z+(5/3-2/3*τ))^τ / ((z+(5/3-2/3*τ))^τ + (r-1)^(1-τ)*(M-z-1+2/3*τ)^τ) := by
    rw [← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ P3.ne']
  rw [e2, pL, div_le_div_iff₀ (by positivity) (by positivity)]
  have k : (r-1)^(1-τ)*((M-z-1+2/3*τ)^τ * rate q M (z-τ)) ≤ (r-1)*((z+(5/3-2/3*τ))^τ * rate q M z) := by
    calc _ ≤ (r-1)^(1-τ)*((r-1)^τ*(z+(5/3-2/3*τ))^τ * rate q M z) := by gcongr
      _ = ((r-1)^(1-τ)*(r-1)^τ)*((z+(5/3-2/3*τ))^τ * rate q M z) := by ring
      _ = _ := by rw [LL]
  have := mul_le_mul_of_nonneg_left k hq.le
  linarith
end
end Critical
