module

public import ThreeWise.Balance
public import ThreeWise.Slots

@[expose] public section

open Finset EMC
noncomputable section
namespace ThreeWise
variable {n k : ℕ}

def deficit (n k : ℕ) : ℝ := ∑ i ∈ range (k+1), bin n i*((k:ℝ)-i)

private theorem shift_rank (hk : k ≤ n) :
    (∑ i ∈ range (k+1), bin n i * ((k:ℝ)-i) * (n-(i:ℝ))) =
      ∑ i ∈ range (k+1), bin n i * (k-(i:ℝ)+1) * i := by
  let g := fun i => bin n i * (k-(i:ℝ)+1) * i
  let f := fun i => bin n i * ((k:ℝ)-i) * (n-(i:ℝ))
  change (∑ i ∈ range (k+1), f i) = ∑ i ∈ range (k+1), g i
  rw [sum_range_succ f,sum_range_succ' g,show f k = 0 by simp [f],
    show g 0 = 0 by simp [g],add_zero,add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have he : bin n (i+1) * ((i:ℝ)+1) = bin n i * ((n:ℝ)-i) := by
    unfold bin
    rw [← Nat.cast_sub (show i ≤ n by omega)]
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold f g
  rw [Nat.cast_add,Nat.cast_one,mul_right_comm (bin n (i+1)),he]
  ring

theorem deficit_bound (hk : k ≤ n) :
    deficit n k * (n-2*(k:ℝ)+3) ≤ (k:ℝ) * S n k := by
  have he := shift_rank hk
  unfold deficit S
  rw [sum_mul,Nat.cast_sum,mul_sum]
  apply le_of_add_le_add_left (a := ∑ i ∈ range (k+1), bin n i * (k-(i:ℝ)+1)*i)
  conv_rhs => rw [← he]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  change _ ≤ _ + (k:ℝ)*bin n i
  rw [mem_range] at hi
  have hh : 0 ≤ ((k:ℝ)-i)*((k:ℝ)-i-1) := by
    rcases (show i ≤ k by omega).eq_or_lt with ht|ht
    · simp [ht]
    have : (i:ℝ)+1 ≤ k := by exact_mod_cast ht
    exact mul_nonneg (by linarith) (by linarith)
  linarith only [mul_nonneg (bin_pos (show i ≤ n by omega)).le hh]

def Light (E : Family n) : Prop :=
  (∑ X ∈ E, (X.card:ℝ)) < (191/1000)*(n:ℝ)*E.card

theorem layer_sum (E : Family n) (f : ℕ → ℝ) :
    ∑ X ∈ E, f X.card = ∑ i ∈ range (n+1), (count E i:ℝ)*f i := by
  have h (i : ℕ) : E.filter (fun X => X.card = i) = layer i univ ∩ E := by
    ext X
    simp [layer,and_comm]
  have eq (i : ℕ) : (count E i : ℝ)*f i =
      ∑ X ∈ E, if X.card = i then f i else 0 := by
    rw [← sum_filter,h,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_iff.mpr (card_finset_fin_le X)))]

theorem count_le (E : Family n) (i : ℕ) : (count E i : ℝ) ≤ bin n i := by
  unfold count bin
  have hh := card_le_card (show layer i univ ∩ E ⊆ layer i univ from inter_subset_left)
  rw [card_powersetCard,card_fin] at hh
  exact_mod_cast hh

theorem light_deficit (E : Family n) (hl : Light E) (hk : k ≤ n) :
    ((k:ℝ)-191/1000*n)*E.card < deficit n k := by
  unfold Light at hl
  have he : ((k:ℝ)-191/1000*n)*E.card < ∑ X ∈ E, ((k:ℝ)-X.card) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  refine he.trans_le ?_
  rw [layer_sum E (fun i => (k:ℝ)-i)]
  unfold deficit
  have heq : n+1 = k+1+(n-k) := by omega
  rw [show range (n+1) = range (k+1+(n-k)) by rw [← heq],sum_range_add]
  refine add_le_of_le_of_nonpos (sum_le_sum fun i hi => ?_) (sum_nonpos fun i _ => ?_)
  · rw [mem_range] at hi
    exact mul_le_mul_of_nonneg_right (count_le E i) (sub_nonneg.mpr
      (by exact_mod_cast (show i ≤ k by omega)))
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
      (by exact_mod_cast (show k ≤ k+1+i by omega)))

end ThreeWise
