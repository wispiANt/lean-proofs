module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open scoped BigOperators
open Set MeasureTheory

namespace WindowMerge

noncomputable section

/-- The finite mean of a deterministic cap attains every mean between the
clip bottom and the original mean. The outcome weights sum to one. -/
theorem cap_mean {ι : Type*} [Fintype ι] (weight cutoff : ι → ℝ) (lo hi target : ℝ)
    (hlohi : lo ≤ hi) (hw : ∑ i, weight i = 1)
    (hlo : ∀ i, lo ≤ cutoff i) (hhi : ∀ i, cutoff i ≤ hi)
    (hmin : lo ≤ target) (hmax : target ≤ ∑ i, weight i * cutoff i) :
    ∃ c ∈ Icc lo hi, (∑ i, weight i * min (cutoff i) c) = target := by
  let f (c : ℝ) := ∑ i, weight i * min (cutoff i) c
  have hf : Continuous f := by
    exact continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_const.min continuous_id))
  have hleft : f lo = lo := by
    simp only [f, min_eq_right (hlo _), ← Finset.sum_mul, hw, one_mul]
  have hright : f hi = ∑ i, weight i * cutoff i := by
    simp only [f, min_eq_left (hhi _)]
  apply intermediate_value_Icc hlohi hf.continuousOn
  rw [hleft, hright]
  exact ⟨hmin, hmax⟩

/-- Signed comparison used in §14.2. The difference of survival profiles
has total integral zero and can change sign only at the cap. -/
theorem cap_signed_comparison (lo hi c : ℝ) (difference slope : ℝ → ℝ)
    (hlo : lo ≤ hi) (hslope : Monotone slope)
    (hbelow : ∀ z ∈ Icc lo hi, z ≤ c → 0 ≤ difference z)
    (habove : ∀ z ∈ Icc lo hi, c < z → difference z ≤ 0)
    (hd : IntervalIntegrable difference volume lo hi)
    (hp : IntervalIntegrable (fun z => slope z * difference z) volume lo hi)
    (hzero : (∫ z in lo..hi, difference z) = 0) :
    (∫ z in lo..hi, slope z * difference z) ≤ 0 := by
  have hcenter : IntervalIntegrable (fun z => slope c * difference z) volume lo hi :=
    hd.const_mul _
  have horder : ∀ z ∈ Icc lo hi, slope z * difference z ≤ slope c * difference z := by
    intro z hz
    by_cases hzc : z ≤ c
    · exact mul_le_mul_of_nonneg_right (hslope hzc) (hbelow z hz hzc)
    · have hcz := lt_of_not_ge hzc
      exact mul_le_mul_of_nonpos_right (hslope hcz.le) (habove z hz hcz)
  calc
    _ ≤ ∫ z in lo..hi, slope c * difference z :=
      intervalIntegral.integral_mono_on hlo hp hcenter horder
    _ = 0 := by rw [intervalIntegral.integral_const_mul, hzero, mul_zero]


def cutoffTail {ι : Type*} [Fintype ι] (weight cutoff : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, weight i * (if z ≤ cutoff i then 1 else 0)

private theorem tail_integrable {ι : Type*} [Fintype ι] (weight cutoff : ι → ℝ)
    (lo hi : ℝ) (slope : ℝ → ℝ) (hs : IntervalIntegrable slope volume lo hi) :
    IntervalIntegrable (fun z => slope z * cutoffTail weight cutoff z) volume lo hi := by
  classical
  have h (i : ι) :
      IntervalIntegrable (fun z => weight i * (Iic (cutoff i)).indicator slope z) volume lo hi :=
    ⟨(hs.1.indicator measurableSet_Iic).const_mul _, (hs.2.indicator measurableSet_Iic).const_mul _⟩
  convert IntervalIntegrable.sum (s := Finset.univ) (fun i _ => h i) using 1
  funext z
  simp only [cutoffTail, Finset.mul_sum, Finset.sum_apply, Set.indicator, Set.mem_Iic]
  apply Finset.sum_congr rfl
  intro i _
  split <;> ring

private theorem tail_integral {ι : Type*} [Fintype ι] (weight cutoff : ι → ℝ)
    (lo hi : ℝ) (hc : ∀ i, cutoff i ∈ Icc lo hi)
    (slope : ℝ → ℝ) (hs : IntervalIntegrable slope volume lo hi) :
    (∫ z in lo..hi, slope z * cutoffTail weight cutoff z) =
      ∑ i, weight i * (∫ z in lo..cutoff i, slope z) := by
  classical
  have h (i : ι) : IntervalIntegrable
      (fun z => weight i * (Iic (cutoff i)).indicator slope z) volume lo hi :=
    ⟨(hs.1.indicator measurableSet_Iic).const_mul _, (hs.2.indicator measurableSet_Iic).const_mul _⟩
  calc
    _ = ∫ z in lo..hi, ∑ i, weight i * (Iic (cutoff i)).indicator slope z := by
      congr 1
      funext z
      simp only [cutoffTail, Finset.mul_sum, Set.indicator, Set.mem_Iic]
      apply Finset.sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => h i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
      have hEq : Iic (cutoff i) = {z | z ≤ cutoff i} := rfl
      rw [hEq, intervalIntegral.integral_indicator (hc i)]

private theorem tail_mean {α : Type*} [Fintype α] (v Y : α → ℝ)
    (lo hi : ℝ) (hY : ∀ i, Y i ∈ Icc lo hi) :
    (∫ z in lo..hi, cutoffTail v Y z) = (∑ i, v i * Y i) - lo * ∑ i, v i := by
  have h := tail_integral v Y lo hi hY (fun _ => 1) intervalIntegrable_const
  simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_sub,
    Finset.sum_sub_distrib, mul_comm lo _, ← Finset.sum_mul] using h

/-- §14.2 in a finite probability space, for a convex test specified by its
nondecreasing integrable slope on the clip. The correction is bounded by
the integral of the slope's magnitude against total discrepancy. -/
theorem cap_convex_order {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w J : ι → ℝ) (u S : κ → ℝ) (lo hi : ℝ)
    (hlohi : lo ≤ hi) (hw : ∑ i, w i = 1) (hu : ∑ i, u i = 1)
    (hJ : ∀ i, J i ∈ Icc lo hi) (hS : ∀ i, S i ∈ Icc lo hi)
    (gain err slope : ℝ → ℝ)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi,
      0 ≤ cutoffTail u S z + (gain z - err z) ∧
        cutoffTail u S z + (gain z - err z) ≤ cutoffTail w J z)
    (hs : IntervalIntegrable slope volume lo hi) (hsmono : Monotone slope)
    (hd : IntervalIntegrable (fun z => gain z - err z) volume lo hi)
    (hsd : IntervalIntegrable (fun z => slope z * (gain z - err z)) volume lo hi)
    (hsabs : IntervalIntegrable (fun z => |slope z| * (gain z + err z)) volume lo hi)
    (hmean : lo ≤ (∑ i, u i * S i) + (∫ z in lo..hi, gain z - err z)) :
    ∃ c ∈ Icc lo hi,
      (∑ i, w i * min (J i) c) = (∑ i, u i * S i) + (∫ z in lo..hi, gain z - err z) ∧
      (∑ i, w i * (∫ z in lo..min (J i) c, slope z)) ≤
        (∑ i, u i * (∫ z in lo..S i, slope z)) +
          (∫ z in lo..hi, |slope z| * (gain z + err z)) := by
  classical
  let D (z : ℝ) := gain z - err z
  have hint (f : ℝ → ℝ) (hf : IntervalIntegrable f volume lo hi) :
      IntervalIntegrable (fun z => f z * cutoffTail w J z) volume lo hi :=
    tail_integrable w J lo hi f hf
  have ht (f : ℝ → ℝ) (hf : IntervalIntegrable f volume lo hi) :
      IntervalIntegrable (fun z => f z * cutoffTail u S z) volume lo hi :=
    tail_integrable u S lo hi f hf
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume lo hi := intervalIntegrable_const
  have haz (z : ℝ) (hz : z ∈ Icc lo hi) : cutoffTail u S z + D z ≤ cutoffTail w J z :=
    (hdiff z hz).2
  have hiJ : IntervalIntegrable (cutoffTail w J) volume lo hi := by simpa using hint _ hone
  have hiS : IntervalIntegrable (cutoffTail u S) volume lo hi := by simpa using ht _ hone
  have hmax : (∑ i, u i * S i) + (∫ z in lo..hi, D z) ≤ ∑ i, w i * J i := by
    have h := intervalIntegral.integral_mono_on hlohi (hiS.add hd) hiJ haz
    rw [intervalIntegral.integral_add hiS hd, tail_mean u S lo hi hS, tail_mean w J lo hi hJ, hu, hw] at h
    linarith
  obtain ⟨c, hc, hcap⟩ := cap_mean w J lo hi _ hlohi hw
    (fun i => (hJ i).1) (fun i => (hJ i).2) hmean hmax
  let K (i : ι) := min (J i) c
  have hK (i : ι) : K i ∈ Icc lo hi := ⟨le_min (hJ i).1 hc.1, min_le_right _ _ |>.trans hc.2⟩
  let L (z : ℝ) := cutoffTail w K z - cutoffTail u S z - D z
  have hbelow (z : ℝ) (hz : z ∈ Icc lo hi) (hzc : z ≤ c) : 0 ≤ L z := by
    have heq : cutoffTail w K z = cutoffTail w J z := by
      simp [cutoffTail, K, le_min_iff, hzc]
    dsimp [L]
    linarith [haz z hz]
  have habove (z : ℝ) (hz : z ∈ Icc lo hi) (hzc : c < z) : L z ≤ 0 := by
    have heq : cutoffTail w K z = 0 := by
      simp [cutoffTail, K, le_min_iff, not_le.mpr hzc]
    dsimp [L, D]
    linarith [(hdiff z hz).1]
  have hiK : IntervalIntegrable (cutoffTail w K) volume lo hi := by
    simpa using tail_integrable w K lo hi _ hone
  have hL : IntervalIntegrable L volume lo hi := (hiK.sub hiS).sub hd
  have hzero : (∫ z in lo..hi, L z) = 0 := by
    dsimp only [L]
    rw [intervalIntegral.integral_sub (hiK.sub hiS) hd, intervalIntegral.integral_sub hiK hiS,
      tail_mean w K lo hi hK, tail_mean u S lo hi hS, hw, hu]
    change (∑ i, w i * K i) = _ at hcap
    linarith
  have hsK := tail_integrable w K lo hi slope hs
  have hsS := ht slope hs
  have hsL : IntervalIntegrable (fun z => slope z * L z) volume lo hi := by
    simp only [L, mul_sub]
    exact (hsK.sub hsS).sub hsd
  have hcompare := cap_signed_comparison lo hi c L slope hlohi hsmono hbelow habove hL hsL hzero
  simp only [L, mul_sub] at hcompare
  rw [intervalIntegral.integral_sub (hsK.sub hsS) hsd, intervalIntegral.integral_sub hsK hsS,
    tail_integral w K lo hi hK slope hs, tail_integral u S lo hi hS slope hs] at hcompare
  have habs : (∫ z in lo..hi, slope z * D z) ≤
      ∫ z in lo..hi, |slope z| * (gain z + err z) := by
    apply intervalIntegral.integral_mono_on hlohi hsd hsabs
    intro z hz
    calc
      _ ≤ |slope z * D z| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hgain z hz), abs_of_nonneg (herr z hz)])
  exact ⟨c, hc, hcap, by linarith⟩

end

end WindowMerge
