module

public import WeightedLimits

@[expose] public section

open Finset MeasureTheory TwoColours
noncomputable section
namespace AllColours.Large

def earlyCap (r : ℕ) (L : ℝ) (i : ℕ) :=
  13 / (r:ℝ) * (4/5)^i + (if i = 1 then 10 / (r:ℝ) else 0) + if i = 0 then 13 / L else 0

def lateCap (L : ℝ) (i : ℕ) :=
  if i = 0 then 8/L else 58/L^2*(4/5)^i + if i = 1 then 44/L^2 else 0

theorem total {r : ℕ} {L : ℝ} (hr : 1024 ≤ r) (hL : 32 ≤ L) (N : ℕ) :
    (∑ i ∈ range (N+1), (earlyCap r L i + lateCap L i)) ≤ 1 := by
  have hr' : (1024:ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 < (r:ℝ) := by linarith
  have h2 : 0 < L := by linarith
  have h4 : (∑ i ∈ range (N+1), (4/5:ℝ)^i) ≤ 5 := by
    linarith only [geom_sum_mul (4/5:ℝ) (N+1),pow_nonneg (by norm_num : (0:ℝ) ≤ 4/5) (N+1)]
  have one (c : ℝ) (hc : 0 ≤ c) : (∑ i ∈ range (N+1), if i = 1 then c else 0) ≤ c := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | assumption
  have hl : (∑ i ∈ range (N+1), lateCap L i) ≤ 8/L+4*(58/L^2)+44/L^2 := by
    have he (i : ℕ) : lateCap L i = 58/L^2*(4/5)^i + (if i = 1 then 44/L^2 else 0) +
        if i = 0 then 8/L-58/L^2 else 0 := by
      by_cases h : i = 0 <;> simp [lateCap,h]
    simp_rw [he]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_ite_eq',sum_ite_eq']
    simp only [mem_range,Nat.zero_lt_succ,↓reduceIte]
    have h := one (44/L^2) (by positivity)
    simp only [sum_ite_eq',mem_range] at h
    linarith only [h,mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 58/L^2)]
  rw [sum_add_distrib]
  unfold earlyCap
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_ite_eq',sum_ite_eq']
  simp only [mem_range,Nat.zero_lt_succ,↓reduceIte]
  have h := one (10/(r:ℝ)) (by positivity)
  simp only [sum_ite_eq',mem_range] at h
  have hs : 1024 ≤ L^2 := by nlinarith
  linarith only [h,hl,mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 13/r),
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 13) (by norm_num) hr',
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10) (by norm_num) hr',
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 13) (by norm_num) hL,
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) (by norm_num) hL,
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 58) (by norm_num) hs,
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 44) (by norm_num) hs]

theorem limits {r : ℕ} {C : Clock r} {m : ℝ → ℝ} {L cap : ℝ}
    (hr : 1024 ≤ r) (hL : 32 ≤ L) (hc : 0 ≤ cap) (hm : Mass C m)
    {f : ℕ → ℝ → ℝ → ℝ} {H : Prices}
    (reg : ∀ j < r-1, Valid (f j))
    (nn : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H k p)
    (early : ∀ d, 1 ≤ d → d ≤ r-1 → ∀ i ≤ r-1-d, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      ∀ v ∈ Set.Ioo 0 p, mult r d i * charge C d (f (d+i-1)) p v ≤
        cap * earlyCap r L i * m v)
    (late : ∀ d, 1 ≤ d → d ≤ r-1 → ∀ i ≤ r-1-d, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      mult r d i * C.lateRate (division H d (d+i)) d p ≤ cap * lateCap L i) :
    ∃ q, Limits C (fun j => tailCost (f j)) H q cap := by
  refine limits_of_joint (fun _ i => cap * (earlyCap r L i + lateCap L i)) reg nn ?_ ?_
  · intro d hd ht i hi
    rw [mul_add]
    refine joint_of_pointwise hm (reg _ (by omega)) ?_ (early d hd ht i hi) (late d hd ht i hi)
    have : 0 < L := by linarith
    unfold earlyCap
    split_ifs <;> positivity
  · intro d _ _
    rw [← mul_sum]
    exact mul_le_of_le_one_right hc ((total hr hL _).trans (by norm_num))

end AllColours.Large
