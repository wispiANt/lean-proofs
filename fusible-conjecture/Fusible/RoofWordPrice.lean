module

public import Fusible.CellLemma
public import Fusible.Splits

@[expose] public section

namespace FusibleNumber.TheoremC.RoofPrice
open GapA2 Cell

/-- Adding an entire block of bits between an aligned prefix and a fine
unit can only increase every nonterminating prefix count. The fine unit
may coincide with the last column of the block. -/
theorem prefix_count_fill (N k a b : ℕ) (t : ℤ) :
    cnt ((N : ℚ)/2^k + 1/2^(k+a+b)) t ≤
      cnt ((N : ℚ)/2^k + 1/2^k - 1/2^(k+a) + 1/2^(k+a+b)) t := by
  let z : ℚ := 1 / 2^b
  let M : ℕ := 2^a - 1
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := div_le_self (by norm_num : (0 : ℚ) ≤ 1) (one_le_pow₀ (by norm_num))
  have hm : (M : ℚ) = 2^a - 1 := by
    dsimp [M]; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have powpos : (0 : ℚ) < 2^a := by positivity
  have hz' : 0 < z / 2^a := div_pos hz powpos
  have hz1' : z / 2^a ≤ 1 :=
    (div_le_self hz.le (one_le_pow₀ (by norm_num))).trans hz1
  have hmz : 0 < ((M : ℚ)+z) / 2^a := div_pos (by positivity) powpos
  have hmz1 : ((M : ℚ)+z) / 2^a ≤ 1 := by rw [div_le_iff₀ powpos, hm]; linarith
  have left : (N : ℚ)/2^k + 1/2^(k+a+b) = (N + z/2^a)/2^k := by
    dsimp [z]; ring
  have right : (N : ℚ)/2^k + 1/2^k - 1/2^(k+a) + 1/2^(k+a+b) =
      (N + ((M : ℚ)+z)/2^a)/2^k := by rw [hm]; dsimp [z]; simp only [pow_add]; field_simp; ring
  rw [left, right, cnt_scale, cnt_scale, cnt_nat_add N hz' hz1',
    cnt_nat_add N hmz hmz1, cnt_scale z a, cnt_scale ((M : ℚ)+z) a, cnt_nat_add M hz hz1]
  omega

/-- The scalar price comparison at an aligned integral ceiling. Here
`k` is the center shift column, `i` the gap column and `q` the
reference column; their ordering includes both boundary equalities. -/
theorem aligned_center_price {U r W : ℚ} {N k i q : ℕ}
    (hki : k ≤ i) (hiq : i ≤ q) (hr : U-r = (N : ℚ)/2^k + 1/2^q)
    (hW : W = r - 1/2^k + 1/2^i) (t : ℤ) : cnt (U-r) t ≤ cnt (U-W) t := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hki
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hiq
  have hw : U-W = (N : ℚ)/2^k + 1/2^k - 1/2^(k+a) + 1/2^(k+a+b) := by linarith
  rw [hr, hw]
  exact prefix_count_fill N k a b t

/-- Word comparison for the six witnessed parents and their extension to
all p = s + 4 and all parent indices. The only membership input is the base. -/
theorem outer_family_price (s n : ℕ) {v : ℚ}
    (hv : v = 67/32 - 1/2^(s+7)) (hf : IsFusible v) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-1/2^q
    let W := r+1/2^(i+1)-1/2^(s+8)
    ∀ t : ℤ, cnt (4-r) t ≤ cnt (4-W) t := by
  intro i q r W t
  have hi : s+7 ≤ i := by
    by_contra! bad
    have gf := Splits.gridF hf (show hmax v ≤ s+6 by change i ≤ _; omega)
    have g67 : EnxLimit.Grid (67/32) (s+6) := by
      apply EnxLimit.gUp (n := 5) _ (by omega)
      exact ⟨67, by norm_num⟩
    have gx := EnxLimit.gSub g67 gf
    rw [show 67/32-v = 1/2^(s+6+1) by rw [hv]; ring] at gx
    exact Splits.not_grid_half _ gx
  apply aligned_center_price (N := 29 * 2^(s+3) + 2) (k := s+8) (i := i+1) (q := q)
    (by omega) (by dsimp [q]; omega) _ (by dsimp [W]; ring)
  dsimp only [r]
  rw [hv]
  push_cast
  simp only [pow_add]
  field_simp
  ring

end FusibleNumber.TheoremC.RoofPrice

#print axioms FusibleNumber.TheoremC.RoofPrice.aligned_center_price

#print axioms FusibleNumber.TheoremC.RoofPrice.outer_family_price
