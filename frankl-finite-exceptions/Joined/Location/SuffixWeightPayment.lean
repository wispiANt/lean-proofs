module

public import Joined.Location.WeightedSuffixExpansion

@[expose] public section

namespace Window.Location

open Finset

/-- A centered increasing score has nonnegative sum on every suffix. -/
theorem nonnegative_centered_suffix_sum {M : ℕ} (v : Fin M → ℝ) (hv : Monotone v)
    (hV : ∑ x,v x = 0) (b : ℕ) :
    0 ≤ ∑ x ∈ (initialSegment M b)ᶜ,v x := by
  let A := initialSegment M b
  let B := Aᶜ
  let Q := ∑ x ∈ B,v x
  have hAB : (∑ x ∈ A,v x)+Q = 0 := by
    rw [sum_add_sum_compl]
    exact hV
  by_cases hb : B.Nonempty
  · obtain ⟨x,hx⟩ := hb
    have hmono : ((A.card:ℝ)*Q) ≥ (B.card:ℝ)*(∑ x ∈ A,v x) := by
      unfold Q
      simp only [← nsmul_eq_mul,← sum_const,← sum_nsmul]
      rw [sum_comm]
      exact sum_le_sum fun x hx => sum_le_sum fun y hy => hv (by
        have hx' : x.val < b := mem_initialSegment.mp hx
        have hy' : b ≤ y.val := le_of_not_gt (fun h => mem_compl.mp hy (mem_initialSegment.mpr h))
        exact (hx'.trans_le hy').le)
    have h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg A.card)
      (by exact_mod_cast (card_pos.mpr ⟨x,hx⟩) : (0:ℝ) < B.card)
    have hQ : (0:ℝ) ≤ ((A.card:ℝ)+B.card)*Q := by nlinarith only [hmono,hAB]
    exact nonneg_of_mul_nonneg_right hQ h
  · have he := not_nonempty_iff_eq_empty.mp hb
    change 0 ≤ Q
    simp [Q,he]

/-- The divisor lost in a single suffix expansion only changes the
weighted regression payment by a factor 1-1/(q+1) if nonuniform suffixes
have length at least q. The full-mesh part cancels by centering. -/
theorem suffix_weight_payment {M : ℕ} (q : ℕ) (v : Fin M → ℝ) (hv : Monotone v)
    (hV : ∑ x,v x = 0) (mass : ℕ → ℝ) (hMass : ∀ k ∈ range M, 0 ≤ mass k)
    (hShort : ∀ k ∈ range M, k+1 < q → k+1 < M → mass k = 0) :
    let A k := (initialSegment M (M-(k+1)))ᶜ
    (1-1/((q:ℝ)+1))*(∑ k ∈ range M,mass k/(k+1:ℝ)*(∑ x ∈ A k,v x)) ≤
      ∑ k ∈ range M,mass k/(k+2:ℝ)*(∑ x ∈ A k,v x) := by
  intro A
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  by_cases hFull : k+1 = M
  · have he : (∑ x ∈ A k,v x) = 0 := by
      unfold A
      rw [hFull,Nat.sub_self]
      have hz : initialSegment M 0 = ∅ := by ext x; simp [initialSegment]
      rw [hz,compl_empty,hV]
    simp only [he,mul_zero,le_refl]
  by_cases hq : q ≤ k+1
  · let W := ∑ x ∈ A k,v x
    have hW : 0 ≤ W := nonnegative_centered_suffix_sum v hv hV _
    have hRatio : 1-1/((q:ℝ)+1) ≤ ((k:ℝ)+1)/((k:ℝ)+2) := by
      have hDen : ((q:ℝ)+1) ≤ (k:ℝ)+2 := by exact_mod_cast (show q+1 ≤ k+2 by omega)
      have hRec := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
        (by positivity : (0:ℝ) < (q:ℝ)+1) hDen
      have he : ((k:ℝ)+1)/((k:ℝ)+2) = 1-1/((k:ℝ)+2) := by
        field_simp
        ring
      rw [he]
      exact sub_le_sub_left hRec _
    have hPay := mul_le_mul_of_nonneg_right hRatio
      (show 0 ≤ mass k/(k+1:ℝ)*W from mul_nonneg (div_nonneg (hMass k hk) (by positivity)) hW)
    exact hPay.trans_eq (by
      have hk₁ : (k:ℝ)+1 ≠ 0 := by positivity
      have hk₂ : (k:ℝ)+2 ≠ 0 := by positivity
      change _ = mass k/(k+2:ℝ)*W
      field_simp [hk₁,hk₂])
  · have hk' := mem_range.mp hk
    rw [hShort k hk (lt_of_not_ge hq) (by omega)]
    simp

end Window.Location
