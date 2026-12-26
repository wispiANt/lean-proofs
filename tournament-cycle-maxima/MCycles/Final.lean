module

public import MCycles.Bridge
public import MCycles.Bound
public import MCycles.Gap

@[expose] public section

/-!
# Every tournament with the most `m`-cycles is doubly regular
-/

namespace SavchenkoEight
open Finset Matrix

/-- **The number of `m`-cycles, `m = k + 1`, in three parts.** -/
theorem count_parts {n : ℕ} (T : Tournament (Fin n)) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k + 1) * ((k + 1) * (T.cycleCount (k + 1) : ℝ)) =
      (n : ℝ) ^ (k + 1) * phi k n (sgn T) + GG k n (sgn T) := by
  have n0 : (n : ℝ) ≠ 0 := by have : (0 : ℝ) < n := by exact_mod_cast hn
                              exact this.ne'
  have W : mW (sgn T) = (n : ℝ) • wW (sgn T) := by
    ext i j; simp only [mW, wW, Matrix.smul_apply, smul_eq_mul]; field_simp
  have W' : ∀ a, mW (sgn T) ^ a = (n : ℝ) ^ a • wW (sgn T) ^ a := fun a => by rw [W, smul_pow]
  rw [count_walks T k hk]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) ((inj_split k (sgn T)).trans ?_)
  · by_cases q : Function.Injective x <;> simp [q]
  rw [sum_wk]
  have c := sum_cn (sgn T) k
  have d : ∑ a ∈ range k, ∑ v, (mW (sgn T) ^ (a + 1)) v v * (mW (sgn T) ^ (k - a)) v v =
      (n : ℝ) ^ (k + 1) *
        ∑ a ∈ range k, ∑ v, (wW (sgn T) ^ (a + 1)) v v * (wW (sgn T) ^ (k - a)) v v := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have ha' := mem_range.mp ha
    rw [W', W']
    simp only [Matrix.smul_apply, smul_eq_mul]
    have : (n : ℝ) ^ (k + 1) = (n : ℝ) ^ (a + 1) * (n : ℝ) ^ (k - a) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [d] at c
  rw [W', Matrix.trace_smul, smul_eq_mul, phi]
  linarith

/-- **Strict comparison.** -/
theorem strict (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) : ∃ N : ℕ, ∀ n, N ≤ n →
    ∀ T D : Tournament (Fin n), D.DoublyRegular → ¬ T.DoublyRegular →
      T.cycleCount m < D.cycleCount m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨U, c, c0, hU, hD⟩ := main_phi k (by omega) h4
  obtain ⟨N, hN⟩ := hU (c / 4) (by linarith)
  obtain ⟨G, hG⟩ := GG_good k
  obtain ⟨C, C0, hC⟩ := hG (c / 4) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * C / c)
  refine ⟨max N (K ^ 2 + 1), fun n hn T D dr ndr => ?_⟩
  have hn1 : 1 ≤ n := by have := le_of_max_le_right hn; omega
  have hnK : K ^ 2 < n := by have := le_of_max_le_right hn; omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hK' : 4 * C < c * K := by rw [div_lt_iff₀ c0] at hK; linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set A := sgn T with hA'
  have hA : IsSgn A := sgn_isSgn T
  have hB : IsSgn (sgn D) := sgn_isSgn D
  obtain ⟨d1, d2⟩ := (doublyRegular_defects D).mp dr
  have b1 := hD n (sgn D) hB hn1 (by rw [xX, d1, zero_div]) (by rw [yY, d2, zero_div])
  have a1 := hN n (le_of_max_le_left hn) hn1 A hA
  have a2 := hC n A hn1 hA
  have b2 := hC n (sgn D) hn1 hB
  have bD : bud (sgn D) = 0 := by rw [bud, d1, d2]; ring
  rw [bD, mul_zero, zero_add] at b2
  have pT := count_parts T hn1 k (by omega)
  have pD := count_parts D hn1 k (by omega)
  -- the budget in scaled form
  have bs : (n : ℝ) ^ 5 * (xX A + 1 / n * yY A) = bud A := by
    simp only [bud, xX, yY]; field_simp
  have s0 := sig_nonneg A
  have e0 := ee_nonneg A
  -- the budget is large
  have big : (K : ℝ) ≤ bud A := by
    by_cases hs : sig A = 0
    · have he : ee A ≠ 0 := fun h => ndr ((doublyRegular_defects T).mpr ⟨hs, h⟩)
      have r : ∀ i, rs A i = 0 := fun i => by
        have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hs i (mem_univ i)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      have g := gap hA r he
      rw [oo_fin] at g
      have : (K : ℝ) ^ 2 ≤ ee A ^ 2 := le_trans (by exact_mod_cast hnK.le) g
      have := abs_le_of_sq_le_sq' this e0
      rw [bud, hs, mul_zero, zero_add]; exact this.2
    · obtain ⟨z, hz⟩ := hA.sig_int
      have z1 : (1 : ℝ) ≤ sig A := by
        rw [hz] at hs ⊢
        have : z ≠ 0 := by rintro rfl; exact hs (by simp)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have q : (K : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : K ≤ n ^ 2 := by nlinarith [Nat.zero_le K, sq_nonneg ((K : ℤ) - 1)]
        exact_mod_cast this
      have : (n : ℝ) ^ 2 * 1 ≤ (n : ℝ) ^ 2 * sig A := by gcongr
      rw [bud]; linarith
  -- combine
  have P0 : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  have f1 : (n : ℝ) ^ 5 * phi k n A ≤ (n : ℝ) ^ 5 * U n - 3 * c / 4 * bud A := by
    have := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ (n : ℝ) ^ 5 by positivity)
    simp only at this
    rw [← bs]; linarith
  have f2 := (abs_le.mp (le_of_eq (rfl : |GG k n A - G n| = _))).2
  have f3 := (abs_le.mp (le_of_eq (rfl : |GG k n (sgn D) - G n| = _))).1
  have g2 := mul_le_mul_of_nonneg_left f2 (show (0 : ℝ) ≤ (n : ℝ) ^ 5 by positivity)
  have g3 := mul_le_mul_of_nonneg_left f3 (show (0 : ℝ) ≤ (n : ℝ) ^ 5 by positivity)
  have g1 := mul_le_mul_of_nonneg_left f1 P0.le
  have key : (n : ℝ) ^ 5 * (2 ^ (k + 1) * ((k + 1) * (T.cycleCount (k + 1) : ℝ))) <
      (n : ℝ) ^ 5 * (2 ^ (k + 1) * ((k + 1) * (D.cycleCount (k + 1) : ℝ))) := by
    rw [pT, pD, b1]
    have pos : 0 < (n : ℝ) ^ (k + 1) * (c / 2 * bud A - 2 * C) := by
      apply mul_pos P0
      have := mul_le_mul_of_nonneg_left big c0.le
      linarith
    linarith
  have l1 := lt_of_mul_lt_mul_left key (by positivity)
  have l2 := lt_of_mul_lt_mul_left l1 (by positivity)
  have l3 := lt_of_mul_lt_mul_left l2 (by positivity)
  exact_mod_cast l3

end SavchenkoEight
