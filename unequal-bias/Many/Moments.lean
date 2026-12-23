module

-- Trimmed copy for the unequal-bias theorem: the common-weight rank bound removed.
-- Adapted from EF.WeightedMoments (Apache-2.0). Replace the odds-at-least-one deficit.
public import Many.Ratios

@[expose] public section

-- Weighted adaptation of ThreeWise.Moments.
open Finset EMC
noncomputable section
namespace EF.Weighted
open ThreeWise (bin bin_pos count count_le)
variable {n k : ℕ} {q : ℝ}

def deficit (q : ℝ) (n k : ℕ) : ℝ := ∑ i ∈ range (k+1), bin n i*q^i*((k:ℝ)-i)

private theorem shift_rank (q : ℝ) (hk : k ≤ n) :
    (∑ i ∈ range (k+1), bin n i * q^i * ((k:ℝ)-i) * (n-(i:ℝ))*q) =
      ∑ i ∈ range (k+1), bin n i * q^i * (k-(i:ℝ)+1) * i := by
  let g := fun i => bin n i * q^i * (k-(i:ℝ)+1) * i
  let f := fun i => bin n i * q^i * ((k:ℝ)-i) * (n-(i:ℝ))*q
  change (∑ i ∈ range (k+1), f i) = ∑ i ∈ range (k+1), g i
  rw [sum_range_succ f,sum_range_succ' g,show f k = 0 by simp [f],
    show g 0 = 0 by simp [g],add_zero,add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have he : bin n (i+1) * ((i:ℝ)+1)  = bin n i * ((n:ℝ)-i) := by
    unfold bin
    rw [← Nat.cast_sub (show i ≤ n by omega)]
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold f g
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination -q^i*q*(k-(i:ℝ))*he

theorem deficit_bound (hq : 0 < q) (hk : k ≤ n) :
    deficit q n k * (q*(n-(k:ℝ))-k) ≤ (k:ℝ) * S q n k := by
  have he := shift_rank q hk
  unfold deficit S
  rw [sum_mul,mul_sum]
  apply le_of_add_le_add_left (a := ∑ i ∈ range (k+1), bin n i * q^i * (k-(i:ℝ)+1)*i)
  conv_rhs => rw [← he]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  change _ ≤ _ + (k:ℝ)*(bin n i*q^i)
  rw [mem_range] at hi
  have le : (i:ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
  have nn := mul_nonneg (bin_pos (show i ≤ n by omega)).le (pow_nonneg hq.le i)
  linarith only [mul_nonneg nn (add_nonneg (sub_nonneg.mpr le)
    (mul_nonneg (show 0 ≤ q+1 by positivity) (sq_nonneg ((k:ℝ)-i))))]

theorem mean_deficit (hq : 0 < q) {E : Family n} {p : Fin n}
    (hs : Right E) (hp : ∀ i, i ≤ p) (hk : k ≤ n) :
    (k:ℝ)*weight q E - n*deg q E p ≤ deficit q n k := by
  rw [layers q E le_rfl,deg_layers q E p le_rfl,mul_sum,mul_sum,← sum_sub_distrib]
  have aux (i : ℕ) : (k:ℝ)*(count E i*q^i) - n*(ThreeWise.degree (layer i univ ∩ E) p*q^i)
      ≤ (count E i:ℝ)*q^i*(k-i:ℝ) := by
    have h := ThreeWise.total_degree (ThreeWise.layer_right hs i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*ThreeWise.degree (layer i univ ∩ E) p := by
      exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h0 (pow_nonneg hq.le i)]
  apply le_trans (sum_le_sum (fun i _ => aux i))
  unfold deficit
  rw [show range (n+1) = range (k+1+(n-k)) by congr 1; omega,sum_range_add]
  refine add_le_of_le_of_nonpos (sum_le_sum fun i hi => ?_) (sum_nonpos fun i _ => ?_)
  · rw [mem_range] at hi
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (count_le E i)
      (pow_nonneg hq.le _)) (sub_nonneg.mpr (by exact_mod_cast (show i ≤ k by omega)))
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
      (by exact_mod_cast (show k ≤ k+1+i by omega)))

end EF.Weighted
