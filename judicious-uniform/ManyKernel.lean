module

public import BoundedSingle

@[expose] public section

open Set TwoColours TwoColours.Binomial
noncomputable section
namespace AllColours.Bounded
variable {n k i : ℕ} {δ z A c u K X : ℝ}

lemma env_nn (n i : ℕ) (hd : 0 ≤ δ) : 0 ≤ Binomial.envelope n i δ :=
  (nn n i (by simp : (0:ℝ) ∈ Icc 0 1)).trans (majorant n i ⟨le_rfl,hd⟩)

lemma many_kernel (hk : 2 ≤ k) (hi : k+i ≤ n) (hz : z ∈ Icc 0 δ) (hd : δ < 1)
    (ha : 0 ≤ A) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hx : X ≤ u * (1-z)^(n-k-i) * (K*z^(k-2+i))) :
    ((n-k).choose i:ℝ) * (max 0 (A*(1-z-u)*z^(k+i-1)*(1-z)^(n-(k+i-1)-1) +
      c*primitive n (k+i-1) z) + X) ≤
      Binomial.envelope (n-k) i δ * z^(k-2) *
        (A*z*(1-z) + max 0 c*z^2/2 + u*K) := by
  let m := Binomial.envelope (n-k) i δ
  have hm : 0 ≤ m := env_nn _ _ (hz.1.trans hz.2)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hz0 := hz.1
  have h1 := sub_nonneg.mpr (hz.2.trans hd.le)
  have he : ((n-k).choose i:ℝ)*z^i*(1-z)^(n-k-i) ≤ m :=
    le_trans (le_of_eq (by unfold prob; ring : _ = prob (n-k) i z)) (majorant _ _ hz)
  have ht : 0 ≤ primitive n (k+i-1) z := by
    simpa [primitive] using Large.primitive_mono n (k+i-1) (by simp : (0:ℝ) ∈ Icc 0 1)
      ⟨hz0,hz.2.trans hd.le⟩ hz0
  have hb : ((n-k).choose i:ℝ)*primitive n (k+i-1) z ≤ z^k / k * m :=
    Large.primitive_bound (by omega) hi hz0 (fun x h => majorant _ _ ⟨h.1,h.2.trans hz.2⟩)
  rw [mul_add,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero,mul_add,
    mul_add (Binomial.envelope _ _ _ * _)]
  apply add_le_add
  · apply max_le (by change 0 ≤ m * _ * _; positivity)
    rw [mul_add]
    apply add_le_add
    · rw [show n-(k+i-1)-1 = n-k-i by omega,show k+i-1 = k-2+1+i by omega,pow_add,pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right he
        (by positivity : 0 ≤ z^(k-2)*(A*z*(1-z))) |>.trans_eq (mul_assoc _ _ _).symm)
      linear_combination ((n-k).choose i:ℝ) * A * z^(k-2) * z * z^i * (1-z)^(n-k-i) * hu
    · have ht' := hb.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (pow_nonneg hz0 k) (by norm_num : (0:ℝ)<2)
          (by exact_mod_cast hk : (2:ℝ) ≤ k)) hm)
      have h := mul_le_mul (le_max_right 0 c) ht' (by positivity) (le_max_left _ _)
      rw [show z^k = z^(k-2)*z^2 by rw [← pow_add,Nat.sub_add_cancel hk]] at h
      unfold m at h
      linarith only [h]
  · apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    rw [pow_add]
    unfold m at he
    linear_combination u * K * z^(k-2) * he

end AllColours.Bounded
