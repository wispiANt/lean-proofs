module

public import Joined.WindowHomogeneous.Average

@[expose] public section

/-! §11: `|M| ≤ τ`, `0 ≤ J ≤ 2τ`, and `ξ > 0`. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

variable {s : HomogeneousSequence} {i : ℕ}

theorem abs_coeff_le (x : Fin (s.N i)) : |s.coeff i x| ≤ s.tau i := by
  unfold HomogeneousSequence.tau maxAbs
  have h : Real.toNNReal |s.coeff i x| ≤
      Finset.univ.sup (fun j => Real.toNNReal |s.coeff i j|) :=
    Finset.le_sup (f := fun j => Real.toNNReal |s.coeff i j|) (Finset.mem_univ x)
  simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h

theorem tau_nonneg : 0 ≤ s.tau i := NNReal.coe_nonneg _

theorem N_two_le (h : Good s i) : 2 ≤ s.N i :=
  h.two_le.trans (Nat.le_mul_of_pos_right _ h.d_pos)

theorem square_sum (h : Good s i) :
    (s.d i:ℝ)*(∑ x, (s.coeff i x)^2) = (s.N i:ℝ)-1 := by
  have hN := N_two_le h
  have h₁ := h.scores.2.2
  have hp : (0:ℝ) < ((s.N i-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < s.N i-1)
  rw [div_eq_one_iff_eq hp.ne'] at h₁
  rw [h₁,Nat.cast_sub (by omega : 1 ≤ s.N i),Nat.cast_one]

theorem square_sum_le (h : Good s i) : (∑ x, (s.coeff i x)^2) ≤ s.r i := by
  have h₁ := square_sum h
  have hd : (0:ℝ) < s.d i := by exact_mod_cast h.d_pos
  have hN : (s.N i:ℝ) = s.r i*s.d i := by
    simp only [HomogeneousSequence.N,Nat.cast_mul]
  rw [hN] at h₁
  by_contra! hc
  nlinarith

theorem tau_pos (h : Good s i) : 0 < s.tau i := by
  refine lt_of_le_of_ne tau_nonneg fun h₀ => ?_
  have hz : ∀ x, s.coeff i x = 0 := fun x => by
    have := abs_coeff_le (s := s) (i := i) x
    rw [← h₀] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have h₁ := square_sum h
  simp only [hz] at h₁
  have hN : (2:ℝ) ≤ s.N i := by exact_mod_cast N_two_le h
  rw [zero_pow two_ne_zero,sum_const_zero,mul_zero] at h₁
  linarith

theorem abs_cubic_le (h : Good s i) : |s.cubic i| ≤ s.tau i := by
  have hr : (0:ℝ) < s.r i := by exact_mod_cast (by have := h.two_le; omega : 0 < s.r i)
  unfold HomogeneousSequence.cubic
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  calc
    _ ≤ ∑ x, |(s.coeff i x)^3| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, s.tau i*(s.coeff i x)^2 := by
      apply sum_le_sum
      intro x _
      rw [abs_pow,pow_succ,sq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_coeff_le x) (sq_nonneg _)
    _ = s.tau i*(∑ x, (s.coeff i x)^2) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_sum_le h) tau_nonneg

theorem pairCubic_nonneg : 0 ≤ s.pairCubic i :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)

theorem pairCubic_le (h : Good s i) : s.pairCubic i ≤ 2*s.tau i := by
  have hr : (0:ℝ) < s.r i := by exact_mod_cast (by have := h.two_le; omega : 0 < s.r i)
  have hN : (0:ℝ) < s.N i := by exact_mod_cast (by have := N_two_le h; omega : 0 < s.N i)
  have hτ : 0 ≤ s.tau i := tau_nonneg
  unfold HomogeneousSequence.pairCubic
  rw [div_le_iff₀ (mul_pos hr hN)]
  let v := s.coeff i
  have hterm (x y : Fin (s.N i)) : |v x-v y|^3 ≤ 2*s.tau i*(v x-v y)^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc
      _ ≤ |v x|+|v y| := abs_sub _ _
      _ ≤ _ := by linarith [abs_coeff_le (s := s) (i := i) x,abs_coeff_le (s := s) (i := i) y]
  have hall : (∑ x, ∑ y, (v x-v y)^2) = 2*(s.N i:ℝ)*∑ x, (v x)^2 := by
    have hz : ∑ x, v x = 0 := h.scores.2.1
    have (x y : Fin (s.N i)) : (v x-v y)^2 = (v x)^2+(v y)^2-2*(v x*v y) := by ring
    simp only [this,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum,hz,mul_zero,sub_zero]
    ring
  have hsym : (∑ x, ∑ y with x < y, (v x-v y)^2) = (s.N i:ℝ)*∑ x, (v x)^2 := by
    have hswap : (∑ x, ∑ y with y < x, (v x-v y)^2) = ∑ x, ∑ y with x < y, (v x-v y)^2 := by
      simp only [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        split_ifs <;> ring
    have hsplit : (∑ x, ∑ y, (v x-v y)^2) =
        (∑ x, ∑ y with x < y, (v x-v y)^2)+∑ x, ∑ y with y < x, (v x-v y)^2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rcases lt_trichotomy x y with hh | hh | hh
      · simp [hh,hh.not_gt]
      · simp [hh]
      · simp [hh,hh.not_gt]
    rw [hswap,hall] at hsplit
    linarith
  calc
    _ ≤ ∑ x, ∑ y with x < y, 2*s.tau i*(v x-v y)^2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => hterm x y
    _ = 2*s.tau i*((s.N i:ℝ)*∑ x, (v x)^2) := by simp only [← mul_sum,hsym]
    _ ≤ 2*s.tau i*((s.N i:ℝ)*s.r i) := by
      gcongr
      exact square_sum_le h
    _ = _ := by ring

theorem projection_nonneg : 0 ≤ s.projection i := by
  unfold HomogeneousSequence.projection
  apply Real.sSup_nonneg
  rintro a ⟨w,_,_,_,rfl⟩
  exact sq_nonneg _

theorem xi_pos (h : Good s i) : 0 < s.xi i := by
  unfold HomogeneousSequence.xi
  have := tau_pos h
  have := discrepancy_nonneg (s := s) (i := i)
  have := projection_nonneg (s := s) (i := i)
  positivity

theorem tau_le_xi : s.tau i ≤ s.xi i := by
  unfold HomogeneousSequence.xi
  have := discrepancy_nonneg (s := s) (i := i)
  have := projection_nonneg (s := s) (i := i)
  linarith [abs_nonneg (s.mu i)]

theorem discrepancy_le_xi : s.discrepancy i ≤ s.xi i := by
  unfold HomogeneousSequence.xi
  have := tau_nonneg (s := s) (i := i)
  have := projection_nonneg (s := s) (i := i)
  linarith [abs_nonneg (s.mu i)]

theorem abs_mu_le_xi : |s.mu i| ≤ s.xi i := by
  unfold HomogeneousSequence.xi
  have := tau_nonneg (s := s) (i := i)
  have := projection_nonneg (s := s) (i := i)
  linarith [discrepancy_nonneg (s := s) (i := i)]

end WindowHomogeneous
