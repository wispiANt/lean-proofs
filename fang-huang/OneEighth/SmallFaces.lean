module
public import FangHuang.Comparison

@[expose] public section
namespace FangHuang
open Finset
variable {n : ℕ}

theorem parity_distance (x y : Vertex n) :
    chi univ x * chi univ y = (-1 : ℝ)^hammingDist x y := by
  unfold chi hammingDist
  rw [← prod_mul_distrib, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> norm_num [hx,hy]

noncomputable def lowerPair (a : ℕ → ℝ) (x y : Vertex n) : ℝ :=
  (a 1 + a 2) + (a 2 - a 1) * (chi univ x * chi univ y) +
    (if x = y then 2 * (a 0 - a 2) else 0)

theorem lowerSum (a : ℕ → ℝ) (F : Finset (Vertex n)) :
    (∑ x ∈ F, ∑ y ∈ F, lowerPair a x y) =
    F.card * ((F.card : ℝ) * (a 1 + a 2)) + (a 2 - a 1) * mass F univ +
      F.card * (2 * (a 0 - a 2)) := by
  have h : (∑ x ∈ F, ∑ y ∈ F, if x = y then 2 * (a 0 - a 2) else 0) =
      F.card * (2 * (a 0 - a 2)) := by
    conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    simp [hx]
  simp only [lowerPair, sum_add_distrib, sum_const, nsmul_eq_mul, h, mass, sq, mul_add]
  rw [sum_mul_sum, mul_sum]
  simp only [mul_sum]

theorem exactPair (a : ℕ → ℝ) (x y : Vertex n) (h : hammingDist x y ≤ 2) :
    lowerPair a x y = 2 * a (hammingDist x y) := by
  simp only [lowerPair, parity_distance, ← hammingDist_eq_zero]
  generalize hammingDist x y = d at *
  interval_cases d <;> norm_num <;> ring

theorem smallFaces (k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) (hd : n ≤ k+2)
    (a : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j)
    (F C : Finset (Vertex n)) (hf : F.card = 2^(n-k))
    (Q : Finset (Fin n)) (b : Q → Bool) (hq : Q.card = k)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) :
    cost a C ≤ cost a F := by
  have eq : C.card = F.card := by rw [cube_card C Q b hc, hq, hf]
  by_cases h : n = k
  · have hf1 : F.card = 1 := by simp [hf,h]
    obtain ⟨x,rfl⟩ := card_eq_one.mp (eq.trans hf1)
    obtain ⟨y,rfl⟩ := card_eq_one.mp hf1
    simp [cost]
  have hc0 := mass_zero C Q b hc univ (by
    intro sub
    have := card_le_card sub
    rw [card_univ,Fintype.card_fin] at this
    omega)
  have dist (x) (hx : x ∈ C) (y) (hy : y ∈ C) : hammingDist x y ≤ 2 := by
    have hs : univ.filter (fun i => x i ≠ y i) ⊆ Qᶜ := by
      intro i hi
      apply mem_compl.mpr
      intro him
      exact (mem_filter.mp hi).2 (((hc x).mp hx ⟨i,him⟩).trans ((hc y).mp hy ⟨i,him⟩).symm)
    apply (card_le_card hs).trans
    rw [card_compl,Fintype.card_fin,hq]
    omega
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  simp only [cost,mul_sum]
  calc
    _ = ∑ x ∈ C, ∑ y ∈ C, lowerPair a x y := by
      exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => (exactPair a x y (dist x hx y hy)).symm
    _ ≤ ∑ x ∈ F, ∑ y ∈ F, lowerPair a x y := by
      rw [lowerSum,lowerSum,eq,hc0,mul_zero]
      gcongr
      exact mul_nonneg (sub_nonneg.mpr (hm 1 2 (by decide) (by omega))) (sq_nonneg _)
    _ ≤ _ := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases hxy : hammingDist x y ≤ 2
      · exact (exactPair a x y hxy).le
      have hne : x ≠ y := by rintro rfl; simp at hxy
      have hb : hammingDist x y ≤ n := by
        simpa [hammingDist] using card_filter_le (univ : Finset (Fin n)) (fun i => x i ≠ y i)
      have hu : chi univ x * chi univ y ≤ 1 := by
        have hs : (chi univ x * chi univ y)^2 = 1 := by rw [mul_pow, chi_sq, chi_sq, one_mul]
        nlinarith [sq_nonneg (chi univ x * chi univ y - 1)]
      rw [lowerPair, ite_eq_right hne]
      linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hm 1 2 (by decide) (by omega))),
        hm 2 _ (by omega) hb]

#print axioms smallFaces
end FangHuang
