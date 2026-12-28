module

public import Joined.Tree.CurvatureActualNormalData
public import Joined.Tree.CurvatureScoreProducts

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Reduce the actual short-cutoff central rows to the normalized
two-part arrays used by the finite normal comparisons. -/
theorem curvature_actual_product_data {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : 2*b.K+1 ≤ b.m) (hO : 2*b.g+1 ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
    (P : ℝ) (hP : 0 < P) (hr : 0 < (a.r : ℝ))
    (hal : b.a ≤ 2/a.r) (hel : b.e ≤ 2/a.r) :
    let n : Fin 2 → ℕ := Fin.cons b.m (fun _ => b.N)
    let k : Fin 2 → ℕ := Fin.cons b.K (fun _ => b.g)
    let w : (i : Fin 2) → Fin (n i) → ℝ := Fin.cons
      (fun j => c (rankPairInside b hm j)/P) (fun _ j => c (rankPairOutside b hm j)/P)
    let v := ∑ i, (𝔼 X ∈ slice (n i) (k i), (score (w i) X)^2)
    let τ := (∑ j, |c j|^3)/((a.r : ℝ)*P^3)
    (∀ i, Centered (w i)) ∧ (∀ i j, |w i j| ≤ 2*(M/P)) ∧
    (∀ i, ((k i : ℝ)/n i)*(∑ j, |w i j|^3) ≤ 2*τ) ∧
    (∀ i, ((k i : ℝ)/n i)*(∑ j, (w i j)^2) ≤ 4*(M/P)^2) ∧
    v ≤ (M/P)^2 ∧
    (∀ o : ChainOrders b,
      score (w 0) (orderedPrefix o.1 b.K)+score (w 1) (orderedPrefix o.2 b.g) =
      score c ((chainOfOrders o).row 0)/P) := by
  intro n k w v τ
  obtain ⟨hCI,hCO,hC,hD,hCubic,hV,hz⟩ := curvature_actual_normal_data f hf hm hK hg
    (by omega) (by omega) m c hc P hP
  dsimp only at hCI hCO hC hD hCubic hV hz
  have hCenter (i : Fin 2) : Centered (w i) := by
    fin_cases i
    · exact hCI
    · exact hCO
  have hCoef (i : Fin 2) (j : Fin (n i)) : |w i j| ≤ 2*(M/P) := by
    fin_cases i
    · exact hC j
    · exact hD j
  have hRate (i : Fin 2) : (k i : ℝ)/n i ≤ 2/a.r := by
    fin_cases i
    · exact hal
    · exact hel
  have hv : v ≤ (M/P)^2 := by
    dsimp only [v]
    rw [Fin.sum_univ_two]
    exact hV
  refine ⟨hCenter,hCoef,?_,?_,hv,hz⟩
  · intro i
    have hCub (j : Fin 2) : 0 ≤ ∑ x, |w j x|^3 := sum_nonneg fun _ _ => by positivity
    have ht : (∑ x, |w i x|^3) ≤ (∑ j, |c j|^3)/P^3 := by
      have he : (∑ x, |w 0 x|^3)+(∑ x, |w 1 x|^3) = (∑ j, |c j|^3)/P^3 := hCubic
      fin_cases i
      · exact (le_add_of_nonneg_right (hCub 1)).trans_eq he
      · exact (le_add_of_nonneg_left (hCub 0)).trans_eq he
    exact (mul_le_mul (hRate i) ht (hCub i) (by positivity)).trans_eq
      (by dsimp only [τ]; ring)
  · intro i
    have hki (i : Fin 2) : 0 < k i := by
      fin_cases i
      · exact (by omega : 0 < b.K)
      · exact (by omega : 0 < b.g)
    have hni (i : Fin 2) : 2*k i+1 ≤ n i := by fin_cases i; exact hI; exact hO
    have h := curvature_score_part_proxy (hki i) (hni i) (w i) (hCenter i) (2*(M/P)) (hCoef i)
    let E (i : Fin 2) := 𝔼 X ∈ slice (n i) (k i), (score (w i) X)^2
    have hE (j : Fin 2) : 0 ≤ E j := expect_nonneg fun _ _ => sq_nonneg _
    have he : E i ≤ v := by
      rw [show v = E 0+E 1 from Fin.sum_univ_two E]
      fin_cases i
      · exact le_add_of_nonneg_right (hE 1)
      · exact le_add_of_nonneg_left (hE 0)
    refine h.trans ((mul_le_mul_of_nonneg_left (he.trans hv) (by norm_num)).trans ?_)
    nlinarith only [sq_nonneg (M/P)]

end WindowTree
