module

public import Joined.Tree.RepairMoment

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- A clipped finite law has centered power norm at most its clip
width, uniformly over all probability weights and orders. -/
theorem clipped_centered_power_norm (S : Finset Ω) (w X : Ω → ℝ)
    (lo hi p : ℝ) (hh : lo ≤ hi) (hp : 0 < p)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hX : ∀ x ∈ S, X x ∈ Set.Icc lo hi) :
    centeredPowerNorm S w p X ≤ hi-lo := by
  let m := ∑ x ∈ S, w x*X x
  have hm₀ : lo ≤ m := calc
    _ = ∑ x ∈ S, w x*lo := by rw [← sum_mul,hn,one_mul]
    _ ≤ m := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX x hx).1 (hw x hx)
  have hm₁ : m ≤ hi := calc
    _ ≤ ∑ x ∈ S, w x*hi :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX x hx).2 (hw x hx)
    _ = _ := by rw [← sum_mul,hn,one_mul]
  have hf (x : Ω) (hx : x ∈ S) : |X x-m| ≤ hi-lo :=
    abs_le.mpr ⟨by linarith only [(hX x hx).1,hm₁],by linarith only [(hX x hx).2,hm₀]⟩
  have hs : (∑ x ∈ S, w x*|X x-m|^p) ≤ (hi-lo)^p := calc
    _ ≤ ∑ x ∈ S, w x*(hi-lo)^p := sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hf x hx) hp.le) (hw x hx)
    _ = _ := by rw [← sum_mul,hn,one_mul]
  change (∑ x ∈ S, w x*|X x-m|^p)^(1/p : ℝ) ≤ _
  refine (Real.rpow_le_rpow ?_ hs (by positivity)).trans_eq ?_
  · exact sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [← Real.rpow_mul (sub_nonneg.mpr hh),mul_one_div_cancel hp.ne',Real.rpow_one]

/-- In a group of bounded size, the greedy mean input costs at most
(C M^2/K) per row at each merge, using only the two clip widths. -/
theorem clipped_merger_mean_per_row (a b K M C s t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hK : 0 < K) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) (hs : s ≤ 2*a*M) (ht : t ≤ 2*b*M) :
    C*s*t/((a+b)*K) ≤ (a+b)*(C*M^2/K) := by
  rw [div_le_iff₀ (by positivity : 0 < (a+b)*K)]
  have hst := mul_le_mul hs ht ht₀ (by positivity)
  have hsq := mul_nonneg (mul_nonneg hC (sq_nonneg M)) (sq_nonneg (a-b))
  rw [show (a+b)*(C*M^2/K)*((a+b)*K) = C*M^2*(a+b)^2 by
    field_simp]
  nlinarith only [mul_le_mul_of_nonneg_left hst hC,hsq]

/-- Centered moments are unchanged by the integer-rank encoding since
its translation is constant on the whole clipped experiment. -/
theorem centered_power_norm_translate (S : Finset Ω) (w X : Ω → ℝ) (c p : ℝ)
    (hn : ∑ x ∈ S, w x = 1) :
    centeredPowerNorm S w p (fun x => X x+c) = centeredPowerNorm S w p X := by
  have h : (∑ x ∈ S, w x*(X x+c)) = (∑ x ∈ S, w x*X x)+c := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
  unfold centeredPowerNorm weightedPowerNorm
  rw [h]
  congr 1
  exact sum_congr rfl (fun x _ => by
    dsimp only
    rw [show X x+c-((∑ y ∈ S, w y*X y)+c) = X x-∑ y ∈ S, w y*X y by ring])

end WindowTree
