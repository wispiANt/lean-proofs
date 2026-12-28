module

public import Joined.Tree.CurvatureActualProductData
public import Joined.Tree.CurvatureNormal

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

/-- The mean of the odd primitive on the actual normalized linear
score, with the separate sampling denominators of the two parts. -/
theorem curvature_actual_odd (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : 2*b.K+1 ≤ b.m) (hO : 2*b.g+1 ≤ b.N)
      (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
      (P κ : ℝ), 0 < P → 0 < κ → κ ≤ b.K → κ ≤ b.g →
      0 < (a.r : ℝ) → b.a ≤ 2/a.r → b.e ≤ 2/a.r →
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ C₀ →
      |P*f.average (fun o _ => originPrimitive (curvaturePhi γ)
        (score c ((chainOfOrders o).row 0)/P))| ≤
        C*((∑ j, |c j|^3)/((a.r : ℝ)*P^2)+(M : ℝ)^2/(κ*P)) := by
  obtain ⟨C,hC,H⟩ := gaussian_curvature_uniform_odd_parts C₀ hC₀
  refine ⟨8*C,by positivity,?_⟩
  intro a b M L f hf hm hK hg hI hO m c hc P κ hP hκ hκI hκO hr hal hel γ hγ hγC
  let n : Fin 2 → ℕ := Fin.cons b.m (fun _ => b.N)
  let k : Fin 2 → ℕ := Fin.cons b.K (fun _ => b.g)
  let w : (i : Fin 2) → Fin (n i) → ℝ := Fin.cons
    (fun j => c (rankPairInside b hm j)/P) (fun _ j => c (rankPairOutside b hm j)/P)
  let τ := (∑ j, |c j|^3)/((a.r : ℝ)*P^3)
  let η := (M : ℝ)/P
  obtain ⟨hw,hCoeff,hCub,hVar,_,hz⟩ := curvature_actual_product_data f hf hm hK hg hI hO m c hc P hP hr hal hel
  have hk (i : Fin 2) : k i ≤ n i := by
    fin_cases i
    · exact (by omega : b.K ≤ b.m)
    · exact (by omega : b.g ≤ b.N)
  have hk₀ (i : Fin 2) : 0 < k i := by
    fin_cases i
    · exact (by omega : 0 < b.K)
    · exact (by omega : 0 < b.g)
  have hκn (i : Fin 2) : κ ≤ n i := by
    fin_cases i
    · exact hκI.trans (by exact_mod_cast (show b.K ≤ b.m by omega))
    · exact hκO.trans (by exact_mod_cast (show b.g ≤ b.N by omega))
  have hMean (i : Fin 2) : expectation (slice (n i) (k i)) (score (w i)) = 0 := by
    rw [expectation,← expect_eq_sum_div_card]
    change smean (univ : Row (n i)) (k i) (fun X => ∑ j ∈ X,w i j) = 0
    rw [smean_linear (by simpa using hk i),show (∑ j,w i j) = 0 from hw i,mul_zero]
  have hVar' (i : Fin 2) : sliceVariance (k i) (score (w i)) ≤ 4*η^2 := by
    rw [sliceVariance,hMean i]
    simp only [sub_zero,expectation,← expect_eq_sum_div_card]
    exact (curvature_score_part_moments (hk₀ i) (hk i) (w i) (hw i) (2*η) (hCoeff i)).2.2.1.trans (hVar i)
  have hTerm (i : Fin 2) :
      (((min (k i) (n i-k i) : ℕ) : ℝ)/n i*(∑ j, |w i j|^3)+
          sliceVariance (k i) (score (w i))/n i) ≤ 2*τ+4*η^2/κ := by
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (show ((min (k i) (n i-k i) : ℕ) : ℝ) ≤ k i by exact_mod_cast min_le_left (k i) (n i-k i)) (Nat.cast_nonneg _)) (by positivity)).trans ?_
      exact hCub i
    · exact (div_le_div_of_nonneg_right (hVar' i) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hκ (hκn i))
  have h := H γ hγ hγC 2 n k hk w hw
  rw [expectation,← expect_eq_sum_div_card,Fin.sum_univ_two] at h
  have he := curvature_pi_two_expect_product (fun i => slice (n i) (k i))
    (fun X Y => originPrimitive (curvaturePhi γ) (score (w 0) X+score (w 1) Y))
  have h0 := h.trans (mul_le_mul_of_nonneg_left (add_le_add (hTerm 0) (hTerm 1)) hC.le)
  have hsum (X : (i : Fin 2) → Row (n i)) : (∑ i, score (w i) (X i)) = score (w 0) (X 0)+score (w 1) (X 1) := Fin.sum_univ_two _
  simp only [hsum] at h0
  rw [he] at h0
  have hE := curvature_private_central_coordinates f hf hm (by omega) (by omega)
    (fun X Y => originPrimitive (curvaturePhi γ) (score (w 0) X+score (w 1) Y))
  change |(𝔼 X ∈ slice b.m b.K, 𝔼 Y ∈ slice b.N b.g,
    originPrimitive (curvaturePhi γ) (score (w 0) X+score (w 1) Y))| ≤ _ at h0
  rw [← hE] at h0
  have hz' (o : ChainOrders b) :
      score (w 0) (orderedPrefix o.1 b.K)+score (w 1) (orderedPrefix o.2 b.g) =
      score c ((chainOfOrders o).row 0)/P := hz o
  have hEq : f.average (fun o _ => originPrimitive (curvaturePhi γ)
      (score (w 0) (orderedPrefix o.1 b.K)+score (w 1) (orderedPrefix o.2 b.g))) =
      f.average (fun o _ => originPrimitive (curvaturePhi γ) (score c ((chainOfOrders o).row 0)/P)) :=
    congrArg f.average (funext fun o => funext fun _ => congrArg _ (hz' o))
  change |f.average (fun o _ => originPrimitive (curvaturePhi γ)
    (score (w 0) (orderedPrefix o.1 b.K)+score (w 1) (orderedPrefix o.2 b.g)))| ≤ _ at h0
  rw [hEq] at h0
  rw [abs_mul,abs_of_pos hP]
  refine (mul_le_mul_of_nonneg_left h0 hP.le).trans ?_
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hL : P*(C*((2*τ+4*η^2/κ)+(2*τ+4*η^2/κ))) ≤ P*(8*C*(τ+η^2/κ)) := by
    apply mul_le_mul_of_nonneg_left _ hP.le
    calc
      _ = (4*C)*τ+(8*C)*(η^2/κ) := by ring
      _ ≤ (8*C)*τ+(8*C)*(η^2/κ) := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) hτ) le_rfl
      _ = _ := by ring
  exact hL.trans_eq (by dsimp only [τ,η]; field_simp <;> ring)

end WindowTree
