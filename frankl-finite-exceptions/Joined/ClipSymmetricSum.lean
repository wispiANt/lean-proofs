module

public import Joined.BridgeBlockWeights
public import Joined.ClipTransferSum

@[expose] public section

/-! The two tails of a clipped monotone vector have the same weighted
bridge error bound. -/

open Finset

namespace Diffuse

theorem bridge_two_sided_log_weights (M L : ℕ) (hL : 0 < L) (hM : 2*L ≤ M)
    (r A K : ℝ) (hr : 0 < r) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (b c : ℕ → ℝ) (hb₀ : ∀ n, 0 ≤ b n) (hc₀ : ∀ n, 0 ≤ c n)
    (hb : ∀ n > 0, b n ≤ K/Real.sqrt (n:ℝ))
    (hc : ∀ n > 0, c n ≤ K/Real.sqrt (n:ℝ))
    (hbm : ∀ n ∈ Ico L (M-L+1), b (n+1) ≤ b n)
    (hcm : ∀ n ∈ Ico L (M-L+1), c (n+1) ≤ c n) :
    (∑ y ∈ Ico L (M-L+1),
      ((b y-b (y+1))+(c (M-y)-c (M-y+1)))*
        (A+Real.log (2+(min y (M-y):ℕ)/r))) ≤
      2*K*(A+Real.log (2+(L:ℝ)/r)+4)/Real.sqrt (L:ℝ) := by
  let I := Ico L (M-L+1)
  have hI (i : ℕ) (hi : i ∈ I) : 0 < i ∧ i ≤ M ∧ M-i ∈ I := by
    have hh := mem_Ico.mp hi
    refine ⟨by omega,by omega,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have ht (y : ℕ) (hy : y ∈ I) :
      ((b y-b (y+1))+(c (M-y)-c (M-y+1)))*(A+Real.log (2+(min y (M-y):ℕ)/r)) ≤
        (b y-b (y+1))*(A+Real.log (2+(y:ℝ)/r))+
          (c (M-y)-c (M-y+1))*(A+Real.log (2+((M-y:ℕ):ℝ)/r)) := by
    rw [add_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hbm y hy))
      apply add_le_add le_rfl
      apply Real.log_le_log (by positivity)
      gcongr
      exact min_le_left _ _
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hcm _ (hI y hy).2.2))
      apply add_le_add le_rfl
      apply Real.log_le_log (by positivity)
      gcongr
      exact min_le_right _ _
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib]
  have hreflect : (∑ y ∈ I, (c (M-y)-c (M-y+1))*(A+Real.log (2+((M-y:ℕ):ℝ)/r))) =
      ∑ y ∈ I, (c y-c (y+1))*(A+Real.log (2+(y:ℝ)/r)) := by
    apply sum_bij (fun y _ => M-y)
    · exact fun y hy => (hI y hy).2.2
    · intro j hj k hk he
      have hj' := (hI j hj).2.1
      have hk' := (hI k hk).2.1
      omega
    · intro y hy
      refine ⟨M-y,(hI y hy).2.2,?_⟩
      have h := (hI y hy).2.1
      omega
    · intros
      rfl
  rw [hreflect]
  have hb' := clipped_log_weight_sum b L (M-L+1) hL (by omega) r A K hr hA hK hb₀ hb
  have hc' := clipped_log_weight_sum c L (M-L+1) hL (by omega) r A K hr hA hK hc₀ hc
  exact (add_le_add hb' hc').trans_eq (by ring)

end Diffuse
