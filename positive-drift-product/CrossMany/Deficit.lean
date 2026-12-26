module
public import CrossMany.Sparse
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {w : ℝ} {m k L : ℕ}

def shortfall (w : ℝ) (m k : ℕ) := (k:ℝ)-m*z w m k

theorem shortfall_nonneg (hw : 0 < w) (hm : 0 < m) (k : ℕ) : 0 ≤ shortfall w m k := by
  unfold shortfall; linarith [z_bound hw hm k]

theorem shortfall_mul (hw : 0 < w) (hm : 0 < m) (k : ℕ) :
    shortfall w m k * S w m k = deficit w m k := by
  have e : z w m k * (m*S w m k) = moment w m k 1 :=
    div_mul_cancel₀ _ (mul_pos (by exact_mod_cast hm) (S_pos hw _ _)).ne'
  unfold shortfall
  rw [sub_mul, mul_comm (m:ℝ),mul_assoc,e]
  unfold S moment deficit ThreeWise.bin
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem shortfall_sum (hw : 0 < w) (hm : 0 < m) (k : ℕ) :
    shortfall w m k * S w m k = ∑ j ∈ range k, S w m j := by
  rw [deficit_sum]
  have e : z w m k * (m*S w m k) = moment w m k 1 :=
    div_mul_cancel₀ _ (mul_pos (by exact_mod_cast hm) (S_pos hw _ _)).ne'
  unfold shortfall
  linarith

theorem shortfall_mono (hw : 0 < w) (hm : 0 < m) {j : ℕ} (hj : j ≤ k) (hk : k ≤ m) :
    shortfall w m j ≤ shortfall w m k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply (ih (by omega)).trans
    unfold shortfall
    push_cast
    linarith [z_upper hw hm (show k < m by omega)]

theorem shortfall_group (hw : 0 < w) (hm : 0 < m) (hk : k ≤ m)
    {ξ : ℝ} (hx : ξ ≤ 1/2)
    (drop : L ≤ k → S w m (k-L) ≤ ξ*S w m k) :
    shortfall w m k ≤ 2*L := by
  by_cases l : L ≤ k
  case neg =>
    have u : (k:ℝ) < L := by exact_mod_cast (show k < L by omega)
    unfold shortfall
    linarith [mul_nonneg (Nat.cast_nonneg m) (z_nonneg hw m k)]
  have b := mul_le_mul_of_nonneg_right (shortfall_mono hw hm (Nat.sub_le k L) hk)
    (S_pos hw m (k-L)).le
  have a := (drop l).trans (mul_le_mul_of_nonneg_right hx (S_pos hw _ _).le)
  have e := b.trans (mul_le_mul_of_nonneg_left a (shortfall_nonneg hw hm k))
  rw [shortfall_sum hw hm] at e
  have d : (∑ i ∈ range L, S w m (k-L+i)) ≤ L*S w m k := by
    have u (i) (hi : i ∈ range L) : S w m (k-L+i) ≤ S w m k := by
      have := mem_range.mp hi
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        fun _ _ _ => by positivity
    simpa using sum_le_sum u
  have eq := shortfall_sum hw hm k
  conv_rhs at eq => rw [← Nat.sub_add_cancel l,sum_range_add]
  apply le_of_mul_le_mul_right _ (S_pos hw m k)
  linarith

theorem family_shortfall (hw : 0 < w) {E : Family m} {p : Fin m}
    (hs : Right E) (hp : ∀ i, i ≤ p) (hm : 0 < m) (hk : k ≤ m)
    (h : shortfall w m k ≤ 2*L)
    (drop : L ≤ k → 2*S w m (k-L) ≤ weight w E) :
    k*weight w E - m*deg w E p ≤ 2*L*weight w E := by
  by_cases l : L ≤ k
  case neg =>
    have u : (k:ℝ) ≤ L := by exact_mod_cast (show k ≤ L by omega)
    unfold deg
    linarith [mul_le_mul_of_nonneg_right u (nonneg hw E),
      mul_nonneg (Nat.cast_nonneg m) (nonneg hw (E.filter fun X => p ∈ X)),
      mul_nonneg (Nat.cast_nonneg L) (nonneg hw E)]
  have a := mean_deficit hw hs hp ((Nat.sub_le k L).trans hk)
  rw [← shortfall_mul hw hm,Nat.cast_sub l] at a
  linarith only [a,mul_le_mul_of_nonneg_right
    ((shortfall_mono hw hm (Nat.sub_le k L) hk).trans h) (S_pos hw m (k-L)).le,
    mul_le_mul_of_nonneg_left (drop l) (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
end CrossMany
