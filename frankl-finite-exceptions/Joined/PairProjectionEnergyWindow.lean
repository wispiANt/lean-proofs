module

public import Joined.PairWindowRates
public import Joined.PrivateProjectionEnergy

@[expose] public section

open Finset Window Filter
open scoped BigOperators Topology

namespace WindowRanks

/-- The twelfth cutoff moment bounds the second moment at the
normalizing scale, with an explicit constant. -/
theorem pair_cutoff_second_from_twelfth (D : PairCutoffSequence) (S : ℕ → ℝ)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i) (hValid : ∀ᶠ i in atTop, (D.tests i).Valid)
    (hMom : BigO (fun i => (D.tests i).average
      (fun o u => |((D.tests i).cutoff o u : ℝ)|^12)) (fun i => (S i)^12)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      (D.tests i).average (fun o u => ((D.tests i).cutoff o u : ℝ)^2) ≤ C*(S i)^2 := by
  obtain ⟨C,hC,hM⟩ := hMom
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [hS,hValid,hM] with i hSi hf hi
  let f := D.tests i
  let A := S i
  have hA : 0 < A := zero_lt_one.trans_le hSi
  have hPt (x : ℝ) : x^2 ≤ A^2+|x|^12/A^10 := by
    by_cases h : |x| ≤ A
    · have hSq := pow_le_pow_left₀ (abs_nonneg x) h 2
      rw [sq_abs] at hSq
      exact hSq.trans (le_add_of_nonneg_right (by positivity))
    · have hLo := le_of_not_ge h
      have hPow := pow_le_pow_left₀ hA.le hLo 10
      have hMul := mul_le_mul_of_nonneg_right hPow (sq_nonneg |x|)
      have hX : x^2 ≤ |x|^12/A^10 := (le_div_iff₀ (pow_pos hA 10)).mpr (by
        rw [mul_comm,← sq_abs x]
        exact hMul.trans_eq (by ring))
      exact hX.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hMass (u : ℝ) : f.average (fun _ _ => u) = u := by
    unfold PrivateRankTests.average Window.expectation
    rw [← expect_eq_sum_div_card]
    have hW : ∑ j, f.weight j = 1 := hf.2.1
    simp only [← sum_mul,expect_const univ_nonempty,hW,one_mul]
  have hUpper : f.average (fun o u => ((f.cutoff o u : ℝ))^2) ≤
      A^2+f.average (fun o u => |(f.cutoff o u : ℝ)|^12)/A^10 := by
    have h (o : ChainOrders (Split.pure (D.s.params i) (D.K i))) (u : Fin f.count) :
        ((f.cutoff o u : ℝ))^2 ≤ A^2+|(f.cutoff o u : ℝ)|^12/A^10 := hPt _
    have hAvg : f.average (fun o u => ((f.cutoff o u : ℝ))^2) ≤
        f.average (fun o u => A^2+|(f.cutoff o u : ℝ)|^12/A^10) := by
      unfold PrivateRankTests.average Window.expectation
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun o _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h o u) (hf.1 u))
        (by positivity)
    refine hAvg.trans_eq ?_
    unfold PrivateRankTests.average Window.expectation
    simp only [mul_add,sum_add_distrib,add_div,← mul_div_assoc,← sum_div,div_div,mul_comm (A^10)]
    have H := hMass (A^2)
    unfold PrivateRankTests.average Window.expectation at H
    rw [H]
  refine hUpper.trans ?_
  have hMom' : f.average (fun o u => |(f.cutoff o u : ℝ)|^12) ≤ C*A^12 := by
    exact (le_abs_self _).trans (by simpa only [A,abs_of_nonneg (pow_nonneg hA.le 12)] using hi)
  refine (add_le_add (le_refl (A^2)) (div_le_div_of_nonneg_right hMom' (pow_nonneg hA.le 10))).trans_eq ?_
  change A^2+C*A^12/A^10 = (1+C)*A^2
  field_simp [hA.ne']
  <;> ring

/-- The coefficient energy required by the rounding proposition
follows from the original projected cutoff and twelfth moment
hypotheses, using both central sampling fractions. -/
theorem pair_projection_coefficient_energy (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (hP : D.Projected) (S : ℕ → ℝ)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hMom : BigO (fun i => (D.tests i).average
      (fun o u => |((D.tests i).cutoff o u : ℝ)|^12)) (fun i => (S i)^12)) :
    BigO (fun i => ∑ x, (D.coeff i x)^2) (fun i => (D.s.params i).r*(S i)^2) := by
  obtain ⟨C,hC,hM⟩ := pair_cutoff_second_from_twelfth D S hS hD.2.2.2.2 hMom
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hM,hP,hD.2.2.2.2,pair_window_room D c₁ hc hD 2,pair_window_part_rates D c₁ hc hD]
    with i hMoment hp hf hRoom hRates
  let a := D.s.params i
  let b := Split.pure a (D.K i)
  let f := D.tests i
  let c := D.coeff i
  let I := initialSegment a.n b.m
  let r := (a.r : ℝ)
  let t (k n : ℕ) : ℝ := ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))
  obtain ⟨hm,_,_,hKi,hgi,hKM,hgM⟩ := hRoom
  obtain ⟨hRI,hRO⟩ := hRates
  have hr : 0 < r := by
    have H := (hD.1.1 i).1.1
    change 0 < ((D.s.params i).r : ℝ)
    exact_mod_cast (show 0 < (D.s.params i).r by omega)
  have hT (k n : ℕ) (hk : 2 ≤ k) (hkn : 9*k ≤ n) (hRate : (1/2 : ℝ) ≤ r*((k : ℝ)/n)) :
      (1 : ℝ)/(4*r) ≤ t k n := by
    have hN : 0 < (n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
    have hn' : 9*(k : ℝ) ≤ n := by exact_mod_cast hkn
    have hFrac : ((k : ℝ)-1)/((n : ℝ)-1) ≤ 1/2 := (div_le_iff₀ hN).mpr (by
      have hK₀ : (0 : ℝ) ≤ k := by positivity
      linarith only [hn',hK₀])
    have hHalf : (1/2 : ℝ) ≤ 1-((k : ℝ)-1)/((n : ℝ)-1) := by linarith
    have hD : (1/2 : ℝ)/r ≤ (k : ℝ)/n := by
      apply (div_le_iff₀ hr).mpr
      rwa [mul_comm]
    calc
      _ = ((1/2 : ℝ)/r)*(1/2) := by ring
      _ ≤ _ := mul_le_mul hD hHalf (by norm_num) (by positivity)
  have hk₂ : 2 ≤ b.K := by change 2 ≤ (Split.pure (D.s.params i) (D.K i)).K; omega
  have hg₂ : 2 ≤ b.g := by change 2 ≤ (Split.pure (D.s.params i) (D.K i)).g; omega
  have hRateO : 1/2 ≤ r*((b.g : ℝ)/b.N) := (show (1/2 : ℝ) ≤ 1 by norm_num).trans hRO.1
  have hBoundI := hT b.K b.m hk₂ hKi hRI.1
  have hBoundO := hT b.g b.N hg₂ hgi hRateO
  obtain ⟨hMean,hSquare⟩ := private_central_score_moments f hf hm (by omega) (by omega)
    (by omega) (by omega) c hp.1
  have H := (private_projected_score_square_le f hf (D.mean i) c hp hMean).trans hMoment
  rw [hSquare] at H
  have hSum : (∑ x, (c x)^2) = (∑ x ∈ I, (c x)^2)+(∑ x ∈ Iᶜ, (c x)^2) := by
    rw [← sum_union disjoint_compl_right,union_compl]
  have hE : (1/(4*r))*(∑ x, (c x)^2) ≤ C*(S i)^2 := by
    rw [hSum,mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_right hBoundI (sum_nonneg fun _ _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_right hBoundO (sum_nonneg fun _ _ => sq_nonneg _))).trans H
  have hFinal : (∑ x, (c x)^2) ≤ (4*C)*(r*(S i)^2) := by
    rw [one_div,mul_comm,← div_eq_mul_inv] at hE
    have H' := (div_le_iff₀ (show 0 < 4*r by positivity)).mp hE
    exact H'.trans_eq (by ring)
  change |∑ x, (c x)^2| ≤ 4*C*|r*(S i)^2|
  have hNonneg : 0 ≤ ∑ x, (c x)^2 := sum_nonneg fun x _ => sq_nonneg (c x)
  rw [abs_of_nonneg hNonneg,abs_of_nonneg (mul_nonneg hr.le (sq_nonneg _))]
  exact hFinal

end WindowRanks
