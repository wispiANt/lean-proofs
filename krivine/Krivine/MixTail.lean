module
public import Krivine.MixTailHead

@[expose] public section

namespace Krivine.Mix
open PowerSeries Finset

lemma baseline_total : HasSum baseline 1 := by
  unfold baseline
  simpa only [Real.sinh_arsinh] using Real.hasSum_sinh (Real.arsinh 1)

lemma tail_sum {x y : ℝ} {c : PowerSeries ℝ} (ht : x*y ≤ 1) (htail : longBudget x y c) :
    ∃ u : ℝ, HasSum (fun n : ℕ => odd c (n+20)) u ∧
      u ≤ 1 - (∑ j ∈ range 20, baseline j) + (1-x*y)*(32/1000) := by
  have hd := sub_nonneg.mpr ht
  obtain ⟨b,hb,hcost⟩ := tail_cost (x*y)
  have hmajor := ((hasSum_nat_add_iff' 20).mpr baseline_total).add (hb.mul_left (1-x*y))
  have hle (j : ℕ) :
      odd c (j+20) ≤ baseline (j+20) + (1-x*y)*tailTerm (x*y) j := by
    unfold tailTerm
    rw [← mul_assoc]
    exact weighted_bound (mul_nonneg hd (B_nonneg _ _)) (htail (j+20) (by omega))
  obtain ⟨u,hu⟩ := Summable.of_nonneg_of_le
    (fun j => odd_nonneg c (j+20)) hle hmajor.summable
  exact ⟨u, hu, (hasSum_le hle hu hmajor).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost.le hd))⟩

theorem saving {x y : ℝ} {c : PowerSeries ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hc : Inverts x y c) (hev : ∀ i, coeff (2*i) c = 0)
    (hfin : shortBudget x y c) (htail : longBudget x y c) : Saving x y c := by
  have ht : x*y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨u,hu,hle⟩ := tail_sum ht.2 htail
  have hs : HasSum (odd c) (u + ∑ j ∈ range 20, odd c j) := (hasSum_nat_add_iff 20).mp hu
  have ho : HasSum (fun n => term c (Real.arsinh 1) (2*n+1)) 0 := by
    convert (hasSum_zero (α := ℝ) (β := ℕ)) using 1
    funext n
    rw [term, show 2*n+1+1 = 2*(n+1) by omega, hev]
    simp
  refine ⟨_, HasSum.even_add_odd (f := term c (Real.arsinh 1)) hs ho, ?_⟩
  linarith [finite_cost ht hc hfin]

end Krivine.Mix
