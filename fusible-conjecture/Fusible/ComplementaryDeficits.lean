module

public import Fusible.RankCoarseBudget

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

private theorem pc_sum_all_ones (k a b : ℕ) (sum : a+b=2^k-1) : pc a+pc b=k := by
  induction k generalizing a b with
  | zero =>
    norm_num at sum
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb,pc_zero]
  | succ k rec =>
    have positive : 1≤(2:ℕ)^k := Nat.one_le_two_pow
    rw [pow_succ] at sum
    have halves : a/2+b/2=(2:ℕ)^k-1 := by omega
    have tail : a%2+b%2=1 := by omega
    have h := rec (a/2) (b/2) halves
    rw [pc_rec a,pc_rec b]
    omega

/-- Complementary positive odd numerators on a power-of-two grid have
total population count one more than the exponent of the sum. -/
theorem complementary_odd_numerator_weight {k a b : ℕ} (odd : a%2=1)
    (sum : a+b=2^k) : pc a+pc b=k+1 := by
  cases k with
  | zero =>
    norm_num at sum
    have ha : a=1 := by omega
    have hb : b=0 := by omega
    simp [ha,hb,pc_one,pc_zero]
  | succ k =>
    have positive : 1≤(2:ℕ)^k := Nat.one_le_two_pow
    rw [pow_succ] at sum
    have halves : a/2+b/2=(2:ℕ)^k-1 := by omega
    have tail : b%2=1 := by omega
    have h := pc_sum_all_ones k (a/2) (b/2) halves
    rw [pc_rec a,pc_rec b]
    omega

/-- Two complementary deficits sharing their reduced exponent satisfy
the exact weight identity used in fine-grid reflection. -/
theorem complementary_deficit_weight {d m a b : ℕ} (dm : d≤m) (odd : a%2=1)
    (sum : (a:ℚ)/2^m+(b:ℚ)/2^m=bit d) :
    pc a+pc b=m-d+1 := by
  have divide : (2:ℚ)^m=2^d*2^(m-d) := by
    rw [←pow_add]
    congr 1
    omega
  have natSum : a+b=2^(m-d) := by
    exact_mod_cast (show (a:ℚ)+b=2^(m-d) from calc
      _ = ((a:ℚ)/2^m+(b:ℚ)/2^m)*2^m := by field_simp
      _ = _ := by rw [sum,divide]; unfold bit; field_simp)
  exact complementary_odd_numerator_weight odd natSum

/-- Once a cell law bounds the two deficit weights and determines their
height excess, reflection eliminates the fine exponent from the price. -/
theorem complementary_reflected_height_bound {d m a b α β p hA hB : ℕ}
    (dm : d≤m) (odd : a%2=1) (sum : (a:ℚ)/2^m+(b:ℚ)/2^m=bit d)
    (budget : α+β+2≤p) (wa : pc a≤α+1) (wb : pc b≤β+1)
    (ha : hA+pc a=m+α+1) (hb : hB+pc b=m+β+1) :
    max hA hB≤d+p-1 := by
  have balance := complementary_deficit_weight dm odd sum
  exact max_le (by omega) (by omega)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.complementary_odd_numerator_weight
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.complementary_deficit_weight
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.complementary_reflected_height_bound
