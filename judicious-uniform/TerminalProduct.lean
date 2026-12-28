module

public import BoundedSingle

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

def X (i : ℕ) (v : ℝ) :=
  P.pref v * slope a w v * ((r-1-1).choose i:ℝ) * (1-eta P.clock v)^(r-1-1-i) /
    (Large.tilt0 r a b v * ((1-v)/b)^(i+1))

def V (i : ℕ) (p : ℝ) := Large.tilt0 r a b p * ((1-p)/b)^(i+1) * eta P.clock p^i

lemma product (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : v ≤ p) (i : ℕ) :
    P.transfer R i p v = P.X i v * P.V i p * P.fee R i p v := by
  rcases le_total v a with g|g
  · simp [transfer,X,(P.left g).2]
  have hq := sub_pos.mpr hv.2
  have hb := P.hb
  have ht := zero_lt_one.trans_le (P.toSplit.tilt_ge r hv g)
  rw [transfer,P.future_right hv g hp h,X,V,div_pow,div_pow,div_pow]
  field_simp

theorem first (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : v ≤ p) (hi : i ≤ 1) :
    P.early R 1 i p v = P.ordinary i v + P.X i v * P.V i p := by
  rw [P.single R (by have := P.rank; omega : i < r-1),P.product R hv hp h]
  rcases le_total v a with g|g
  · simp [X,(P.left g).2]
  rw [P.fee_one R hi g hv.2.le,mul_one]

end AllColours.Bounded.Data
