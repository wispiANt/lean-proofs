module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Joined.Window.RankExpansion

@[expose] public section

open Finset

namespace Window

theorem rank_weight_pos {a : Parameters} {b : Split a} {j : ℤ} (h : (b.rank j).Nonempty) :
    0 < b.W j := by
  have hR := card_pos.mpr h
  obtain ⟨X, hX⟩ := h
  have hS : (slice a.n a.d).Nonempty := ⟨X, (mem_filter.mp hX).1⟩
  exact div_pos (by exact_mod_cast hR) (by exact_mod_cast card_pos.mpr hS)

private theorem rank_weight_nonneg {a : Parameters} (b : Split a) (j : ℤ) : 0 ≤ b.W j := by
  unfold Split.W
  positivity

theorem negative_rank_step {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (h0 : (b.rank 0).Nonempty)
    (hk : 0 < (b.K : ℝ)) (hU : 0 < (b.m : ℝ) - b.K)
    (hg : 0 < (b.g : ℝ)) (hv : 0 < (b.N : ℝ) - b.g) (l : ℕ) (hl : l < b.K) :
    b.W (- ((l + 1 : ℕ) : ℤ)) ≤ b.W (- (l : ℤ)) * (1 - (l : ℝ) / b.K) *
      Real.exp (-b.ell) := by
  let j := - ((l + 1 : ℕ) : ℤ)
  have hj : j + 1 = - (l : ℤ) := by dsimp [j]; omega
  have hℓ : (l : ℝ) < b.K := by exact_mod_cast hl
  have hOne : 0 ≤ 1 - (l : ℝ) / b.K := by
    exact sub_nonneg.mpr ((div_le_one hk).mpr hℓ.le)
  change b.W j ≤ _
  by_cases hJ : (b.rank j).Nonempty
  · obtain ⟨hjk, hJkm, hgJ, hgJN⟩ := rank_bounds hm hK hJ
    obtain ⟨_, hkM, _, _⟩ := rank_bounds hm hK h0
    have hJ' : (b.rank (j + 1)).Nonempty := by
      refine rank_nonempty_of_bounds hm hK ?_ ?_ ?_ ?_ <;> dsimp [j] at * <;> omega
    have hVid : (b.N : ℝ) - b.g ≥ (l : ℝ) + 1 := by
      have h := (show (b.g : ℤ) + (l + 1 : ℕ) ≤ b.N by dsimp [j] at hgJN; omega)
      have h' : (b.g : ℝ) + (l : ℝ) + 1 ≤ b.N := by exact_mod_cast h
      linarith
    let u := (b.m : ℝ) - b.K
    let v := (b.N : ℝ) - b.g
    let k := (b.K : ℝ)
    let g := (b.g : ℝ)
    let base := u * g / (k * v)
    have hBase : 0 < base := div_pos (mul_pos hU hg) (mul_pos hk hv)
    have hL : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hvL : 0 < v - (l : ℝ) := by dsimp [v]; linarith
    have hkL : 0 < k - (l : ℝ) := sub_pos.mpr hℓ
    have hpJ := rank_weight_pos hJ
    have hRatio := rank_ratio b j hm hK hJ
    have hExp : Real.exp (-b.ell) = base⁻¹ := by
      have hlog : b.ell = Real.log base := by
        unfold Split.ell Split.a Split.e base u v k g
        congr 1
        have hm' : (0 : ℝ) < b.m := by linarith
        have hN' : (0 : ℝ) < b.N := by linarith
        field_simp
      rw [hlog, Real.exp_neg, Real.exp_log hBase]
    have hLower : base * (k / (k - l)) ≤ rankRatio b j := by
      have he : rankRatio b j =
          (u + ((l : ℝ) + 1)) * (g + ((l : ℝ) + 1)) / ((k - l) * (v - l)) := by
        unfold rankRatio j
        push_cast
        unfold u g k v
        ring
      rw [he]
      have hb : base * (k / (k - l)) = u * g / ((k - l) * v) := by
        unfold base
        have hk' : k ≠ 0 := hk.ne'
        have hv' : v ≠ 0 := hv.ne'
        field_simp [hk', hv']
      rw [hb]
      exact div_le_div₀ (mul_nonneg (by dsimp [u]; linarith) (by dsimp [g]; linarith))
        (mul_le_mul (by linarith) (by linarith) hg.le (by dsimp [u]; linarith))
        (mul_pos hkL hvL) (mul_le_mul_of_nonneg_left (by linarith) hkL.le)
    have hWp : 0 < base * (k / (k - l)) := mul_pos hBase (div_pos hk hkL)
    have hNext : b.W j ≤ b.W (j + 1) / (base * (k / (k - l))) :=
      (le_div_iff₀ hWp).mpr (by
        rw [mul_comm]
        exact (le_div_iff₀ hpJ).mp (hLower.trans_eq hRatio.symm))
    rw [hj, hExp] at *
    refine hNext.trans_eq ?_
    change b.W (-(l : ℤ)) / (base * (k / (k - l))) =
      b.W (-(l : ℤ)) * (1 - (l : ℝ) / k) * base⁻¹
    have hk' : k ≠ 0 := hk.ne'
    field_simp [hk']
  · have he := not_nonempty_iff_eq_empty.mp hJ
    have hf : b.W j = 0 := by simp [Split.W, he]
    rw [hf]
    exact mul_nonneg (mul_nonneg (rank_weight_nonneg b _) hOne) (Real.exp_pos _).le

theorem negative_rank_decay {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (h0 : (b.rank 0).Nonempty)
    (hk : 0 < (b.K : ℝ)) (hU : 0 < (b.m : ℝ) - b.K)
    (hg : 0 < (b.g : ℝ)) (hv : 0 < (b.N : ℝ) - b.g) :
    ∀ l : ℕ, b.W (- (l : ℤ)) ≤ b.W 0 *
      Real.exp (-(b.ell * l) - (l : ℝ) * ((l : ℝ) - 1) / (2 * b.K)) := by
  have main (l : ℕ) (hl : l ≤ b.K) : b.W (- (l : ℤ)) ≤ b.W 0 *
      Real.exp (-(b.ell * l) - (l : ℝ) * ((l : ℝ) - 1) / (2 * b.K)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hl' : l ≤ b.K := (Nat.le_succ _).trans hl
      have hstep := negative_rank_step b hm hK h0 hk hU hg hv l hl
      have hstep' : 1 - (l : ℝ) / b.K ≤ Real.exp (-((l : ℝ) / b.K)) := by
        simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((l : ℝ) / b.K))
      have hlt : (l : ℝ) ≤ b.K := by exact_mod_cast hl'
      have hNon : 0 ≤ 1 - (l : ℝ) / b.K := sub_nonneg.mpr ((div_le_one hk).mpr hlt)
      refine hstep.trans ?_
      calc
        _ ≤ (b.W 0 * Real.exp (-(b.ell * l) - (l : ℝ) * ((l : ℝ) - 1) / (2 * b.K))) *
            Real.exp (-((l : ℝ) / b.K)) * Real.exp (-b.ell) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (ih hl') hstep' hNon
              (mul_nonneg (rank_weight_nonneg b _) (Real.exp_pos _).le))
            (Real.exp_pos _).le
        _ = _ := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          push_cast
          ring
  intro l
  by_cases hl : l ≤ b.K
  · exact main l hl
  · have he : b.rank (- (l : ℤ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      have ho := (mem_filter.mp hX).2
      change (prefixCount b.m X : ℤ) - b.K = -(l : ℤ) at ho
      omega
    simp only [Split.W, he, card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (rank_weight_nonneg b 0) (Real.exp_pos _).le

end Window
