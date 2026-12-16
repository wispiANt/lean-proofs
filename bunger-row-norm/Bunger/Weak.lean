module

public import Bunger.Column

@[expose] public section

open Matrix Finset
noncomputable section
namespace Bunger

variable {I : Type} [Fintype I] [DecidableEq I]

theorem strengthened (A : Matrix I I ℝ) (hn : 3 ≤ Fintype.card I)
    (h : ∀ i, (Fintype.card I : ℝ) - 1 ≤
      gamma (Fintype.card I) * A i i ^ 2 + ∑ j ∈ univ.erase i, A i j ^ 2) : Weak A := by
  let m := (Fintype.card I : ℝ) - 1
  have hm : 2 ≤ m := by unfold m; linarith [show (3 : ℝ) ≤ Fintype.card I by exact_mod_cast hn]
  let g := gamma (m+1)
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_contra hnw
  obtain ⟨d,q,hc,_⟩ := certificate A hnw (show 0 < m by linarith)
  have hr (i) : m*d i^2 ≤ (∑ j, (d i * A i j)^2) + (g-1)*(d i*A i i)^2 := by
    have hi := mul_le_mul_of_nonneg_right (h i) (sq_nonneg (d i))
    simp only [mul_pow, ← mul_sum]
    rw [← sum_erase_add univ (fun j ↦ A i j ^ 2) (mem_univ i)]
    unfold g m
    rw [sub_add_cancel]
    linarith
  have hl := sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ column rfl hm hc j
  apply hl.not_ge
  simp only [weighted, energy, sum_add_distrib]
  rw [sum_comm]
  simpa only [sum_add_distrib, g] using sum_le_sum (s := univ) (fun i _ ↦ hr i)

lemma gamma_gt {n : ℝ} (hn : 3 ≤ n) : 1 < gamma n := by
  rw [gamma, lt_div_iff₀ (by positivity)]
  nlinarith

theorem ordinary (A : Matrix I I ℝ) (hn : 3 ≤ Fintype.card I)
    (h : ∀ i, (Fintype.card I : ℝ) - 1 ≤ ∑ j, A i j ^ 2) : Weak A := by
  apply strengthened A hn
  intro i
  refine (h i).trans ?_
  rw [← sum_erase_add _ _ (mem_univ i), add_comm]
  exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg _)
    (gamma_gt (by exact_mod_cast hn)).le) _

private lemma two_aux (a b c d : ℝ) (ha : 1 ≤ a^2+b^2) (hd : 1 ≤ c^2+d^2)
    (had : |d| ≤ |a|) : ∃ x y : ℝ, x ≠ 0 ∧ |x| ≤ |a*x+b*y| ∧ |y| ≤ |c*x+d*y| := by
  by_cases h : 1 ≤ |a|
  · exact ⟨1,0,one_ne_zero,by simpa,by simp⟩
  have h1 : 0 < 1-|a| := by linarith
  have hb : b ≠ 0 := by
    intro he
    subst b
    nlinarith [sq_abs a, abs_nonneg a]
  have hbc : (1-|a|)*(1+|d|) ≤ |c*b| := by
    have e₁ : (1-|a|)*(1+|d|) ≤ b^2 := by nlinarith [sq_abs a]
    have e₂ : (1-|a|)*(1+|d|) ≤ c^2 := by nlinarith [sq_abs d, abs_nonneg d]
    have e := mul_le_mul e₁ e₂ (by positivity) (sq_nonneg _)
    nlinarith [sq_abs (c*b), abs_nonneg (c*b), show 0 ≤ (1-|a|)*(1+|d|) by positivity]
  let y := if 0 ≤ a then 1-|a| else -(1-|a|)
  have hy : |y| = 1-|a| := by unfold y; split <;> simp only [abs_neg, abs_of_pos h1]
  refine ⟨b,y,hb,?_,?_⟩
  · rw [mul_comm a, ← mul_add, abs_mul]
    have e : |a+y| = 1 := by
      unfold y
      split
      next h => simp [abs_of_nonneg h]
      next h => simp [abs_of_neg (lt_of_not_ge h)]
    rw [e,mul_one]
  · have e := abs_sub_le (c*b+d*y) 0 (d*y)
    simp only [add_sub_cancel_right, sub_zero, zero_sub, abs_neg, abs_mul d, hy] at e
    rw [hy]
    linarith

theorem two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i, (1 : ℝ) ≤ ∑ j, A i j ^ 2) : Weak A := by
  simp only [Fin.sum_univ_two] at h
  rcases le_total |A 1 1| |A 0 0| with he|he
  · obtain ⟨x,y,hx,h₁,h₂⟩ := two_aux _ _ _ _ (h 0) (h 1) he
    refine ⟨![x,y],fun e ↦ hx (congrFun e 0),fun i ↦ ?_⟩
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,h₁,h₂]
  · obtain ⟨x,y,hx,h₁,h₂⟩ := two_aux (A 1 1) (A 1 0) (A 0 1) (A 0 0)
      (by linarith [h 1]) (by linarith [h 0]) he
    refine ⟨![y,x],fun e ↦ hx (congrFun e 1),fun i ↦ ?_⟩
    rw [add_comm] at h₁ h₂
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,h₁,h₂]

theorem row_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (h : ∀ i, (n : ℝ) - 1 ≤ ∑ j, A i j ^ 2) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i| := by
  rcases hn.eq_or_lt with e|e
  · subst n
    apply two
    intro i
    have hi := h i
    norm_num only [Nat.cast_ofNat, show (2 : ℝ)-1 = 1 by norm_num] at hi
    exact hi
  exact ordinary A (by simp; omega) (by simpa only [Fintype.card_fin] using h)

end Bunger
