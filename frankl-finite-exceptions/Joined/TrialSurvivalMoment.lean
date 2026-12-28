module

public import Joined.TrialCutoffTailMoment
public import Joined.TrialMajorant

@[expose] public section

open Finset
open scoped BigOperators NNReal
namespace Window.Pairs

theorem trial_survival_moment (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b)
    (μ : ℤ → ℝ) (p : ℤ → ℝ≥0) (S A : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hm : ∀ x ∈ Icc a b, 0 ≤ μ x) (hu : ∑ x ∈ Icc a b, μ x = 1)
    (hs : ∀ z ∈ Icc a b, (∑ x ∈ Icc z b, μ x) = ((Icc z b).sup p : ℝ≥0))
    (hp : ∀ z ∈ Icc a b, |(p z : ℝ) - baseline z| * (z.natAbs : ℝ)^16 ≤ A^4*S^16) :
    ∀ h : ℝ, 0 ≤ h → h ≤ 3 →
      (∑ x ∈ Icc a b, μ x * |(x : ℝ)| ^ h) ≤ (192*A)^(h/3)*S^h := by
  intro h h0 h3
  let q (i : ℤ) := ∑ x ∈ Icc a b, μ x * |cutoffDifference x i|
  have hq (i) (_ : i ∈ Ioc a b) : 0 ≤ q i ∧ q i ≤ 1 := by
    refine ⟨sum_nonneg fun x hx => mul_nonneg (hm x hx) (abs_nonneg _), ?_⟩
    refine le_trans ?_ hu.le
    refine sum_le_sum fun x hx => mul_le_of_le_one_right (hm x hx) ?_
    unfold cutoffDifference baseline
    split_ifs <;> norm_num
  refine trial_cutoff_power_moment (Icc a b) μ id S A h (by linarith) (by linarith)
    h0 h3 hm hu (trial_cutoff_third_moment _ _ _ a b S A q ha hb hS hA hm
      (fun _ hx => hx) hq ?_ (fun _ _ => le_rfl))
  intro i hi
  obtain ⟨lo,hi'⟩ := mem_Ioc.mp hi
  have hiab := mem_Icc.mpr ⟨lo.le,hi'⟩
  have h₄ := pow_le_of_le_one (hq i hi).1 (hq i hi).2 (by decide : (4 : ℕ) ≠ 0)
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (i.natAbs : ℝ)^16)).trans ?_
  have hfilter : (Icc a b).filter (fun x => i ≤ x) = Icc i b := by
    ext x
    simp only [mem_filter, mem_Icc]
    omega
  have hit : (∑ x ∈ Icc a b, if i ≤ x then μ x else 0) = ((Icc i b).sup p : ℝ≥0) := by
    rw [← sum_filter,hfilter,hs i hiab]
  by_cases hpos : 0 < i
  · have eq : q i = ((Icc i b).sup p : ℝ≥0) := by
      refine (sum_congr rfl ?_).trans hit
      intro x _
      unfold cutoffDifference baseline
      rw [ite_eq_right (not_le.mpr hpos)]
      split <;> norm_num
    obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup (Icc i b) (nonempty_Icc.mpr hi') p
    obtain ⟨hij,hjb⟩ := mem_Icc.mp hj
    have h := hp j (mem_Icc.mpr ⟨lo.le.trans hij,hjb⟩)
    rw [eq,hmax]
    unfold baseline at h
    rw [ite_eq_right (show ¬ j ≤ 0 by omega), sub_zero, abs_of_nonneg (p j).coe_nonneg] at h
    refine le_trans ?_ h
    gcongr
    omega
  · have eq : q i = 1 - ((Icc i b).sup p : ℝ≥0) := by
      rw [← hu, ← hit, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold cutoffDifference baseline
      rw [ite_eq_left (le_of_not_gt hpos)]
      split <;> norm_num
    have h := hp i hiab
    unfold baseline at h
    rw [ite_eq_left (le_of_not_gt hpos)] at h
    rw [eq]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
    have hl : (p i : ℝ) ≤ ((Icc i b).sup p : ℝ≥0) := by
      exact_mod_cast (le_sup (f := p) (mem_Icc.mpr ⟨le_rfl,hi'⟩))
    linarith [neg_le_abs ((p i : ℝ)-1)]

end Window.Pairs
