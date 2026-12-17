module

public import Threewise.Resample

@[expose] public noncomputable section
namespace Threewise
open scoped BigOperators
variable {n : ℕ}

theorem up_sect {X : Family n} (hX : Up X) (I : Finset (Fin n)) (s : Cube n) :
    Up (sect X I s) := by
  intro x hx y hy
  simp only [sect, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  apply hX _ hx
  intro j
  by_cases h : j ∈ I
  · simp [fixBits, h]
  · simpa [fixBits, h] using hy j

theorem bias_eq_dens_ratio {X : Family n} (hX : Up X) (hd : 0 < dens X) (i : Fin n) :
    bias X i = dens (sect X {i} 1) / dens X - 1 := by
  have h : (𝔼 x, mu X x) = 1 := by
    unfold mu
    rw [← Finset.expect_div]
    exact div_self hd.ne'
  rw [← err_singleton_eq_bias hX i 1]
  calc
    _ = (𝔼 x, (mu X (fixBits {i} 1 x) - mu X x)) := by
      apply Finset.expect_congr rfl
      intro x _
      apply abs_of_nonneg
      apply sub_nonneg.mpr
      apply mu_mono_bit hX
      intro j
      by_cases hj : j = i <;> simp [fixBits, hj]
    _ = _ := by
      rw [Finset.expect_sub_distrib, h]
      simp only [mu, dens, Finset.expect_div, ind, sect, Finset.mem_filter,
        Finset.mem_univ, true_and]

theorem exists_restriction {X : Family n} (hX : Up X) (hd : 0 < dens X)
    {l : ℝ} (hl : 0 < l) :
    ∃ I : Finset (Fin n), let Y := sect X I 1
      Up Y ∧ dens X ≤ dens Y ∧ (I.card : ℝ) * l ≤ -Real.log (dens X) ∧
      (∀ i, bias Y i ≤ Real.exp l - 1) ∧
      ∀ J : Finset (Fin n), dens (sect Y J 1) ≤ Real.exp (l * J.card) * dens Y := by
  obtain ⟨I, _, hI⟩ := Finset.exists_max_image Finset.univ
    (fun J : Finset (Fin n) => dens (sect X J 1) / Real.exp (l * J.card))
    Finset.univ_nonempty
  let Y := sect X I 1
  have hY : Up Y := up_sect hX _ _
  have he : sect X ∅ 1 = X := by
    have h (x : Cube n) : fixBits ∅ 1 x = x := by funext j; simp [fixBits]
    ext x
    simp [sect, h]
  have hm : dens X * Real.exp (l * I.card) ≤ dens Y := by
    apply (le_div_iff₀ (Real.exp_pos _)).mp
    simpa [he, Y] using hI ∅ (Finset.mem_univ _)
  have hdY : dens X ≤ dens Y := by
    exact le_trans (le_mul_of_one_le_right hd.le (Real.one_le_exp_iff.mpr
      (mul_nonneg hl.le (Nat.cast_nonneg _)))) hm
  have hp := hd.trans_le hdY
  have hc : (I.card : ℝ) * l ≤ -Real.log (dens X) := by
    have hb : dens Y ≤ 1 := Finset.expect_le Finset.univ_nonempty fun x _ => by
      unfold ind
      split <;> norm_num
    have hlog := Real.log_le_log (mul_pos hd (Real.exp_pos _)) (hm.trans hb)
    rw [Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at hlog
    linarith
  have hj (J : Finset (Fin n)) :
      dens (sect Y J 1) ≤ Real.exp (l * J.card) * dens Y := by
    have heq : sect Y J 1 = sect X (I ∪ J) 1 := by
      have h (x : Cube n) : fixBits I 1 (fixBits J 1 x) = fixBits (I ∪ J) 1 x := by
        funext j
        by_cases hi : j ∈ I <;> simp [fixBits, hi]
      ext x
      simp [Y, sect, h]
    rw [heq]
    have hu := (div_le_iff₀ (Real.exp_pos _)).mp (hI (I ∪ J) (Finset.mem_univ _))
    refine hu.trans ?_
    calc
      _ ≤ dens Y / Real.exp (l * I.card) * Real.exp (l * (I.card + (J.card : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hp.le (Real.exp_pos _).le)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hl.le
        exact_mod_cast Finset.card_union_le I J
      _ = _ := by
        rw [mul_add, Real.exp_add, ← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne', mul_comm]
  refine ⟨I, hY, hdY, hc, ?_, hj⟩
  intro i
  rw [bias_eq_dens_ratio hY hp]
  refine sub_le_sub ?_ le_rfl
  exact (div_le_iff₀ hp).mpr (by simpa using hj {i})

end Threewise
