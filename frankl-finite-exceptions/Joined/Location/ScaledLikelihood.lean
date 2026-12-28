module

public import Joined.Location.CentralRankBand
public import Joined.Location.LikelihoodBounds

@[expose] public section

namespace Window.Location

open Finset

/-- The finite likelihood theorem in the error scales of (20.2).
The hypotheses are the geometric, rank-moment and tail estimates. -/
theorem hypergeometric_likelihood_at_scale {a a' : Parameters} (b : Split a) (b' : Split a')
    (hd : a.d = a'.d) (hK : b.K = b'.K)
    (hm : b.m ≤ a.n) (hm' : b'.m ≤ a'.n) (hk : b.K ≤ a.d)
    {J : ℕ} (hJ : 0 < J) (m₁ m₂ e K lam C D : ℝ)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (he : 0 ≤ e)
    (hKK : 0 < K) (hlam : 1/100 ≤ lam)
    (hC : 0 < C) (hD : 0 ≤ D)
    (hInside : b'.m ≤ b.m) (hOutside : b.N ≤ b'.N)
    (hJ₁ : (J : ℝ) ≤ m₁) (hJ₂ : (J : ℝ) ≤ m₂) (hBand : (lam/K)*(J:ℝ) ≤ 1)
    (hK₁ : K/2 ≤ m₁) (hK₂ : K/2 ≤ m₂)
    (hRanks : ∀ j : ℤ, |j| ≤ J → (b.rank j).Nonempty ∧ (b'.rank j).Nonempty)
    (hBases : ∀ j : ℤ, |j| ≤ J →
      m₁ ≤ (b'.m : ℝ) - b'.K - j ∧ m₂ ≤ (b.N : ℝ) - b.g + j + 1)
    (hMass : |(∑ j ∈ rankBand J, b.W j) - 1| ≤ e)
    (hMass' : |(∑ j ∈ rankBand J, b'.W j) - 1| ≤ e)
    (he₁ : e ≤ D*(lam^2/K))
    (hFirst : |∑ j ∈ rankBand J, b'.W j*(j:ℝ)| ≤ D)
    (hSecond : (∑ j ∈ rankBand J, b'.W j*(j:ℝ)^2) ≤ D*K)
    (hGeom : ((b.m:ℝ)-b'.m)/m₁+((b'.N:ℝ)-b.N)/m₂ ≤ C*lam/K)
    (hSmall : 2*(C*lam/K)*(J:ℝ) ≤ 1)
    (hNorm : (D+100*C*D+(4*C^2+200*C)*D)*(lam^2/K) ≤ 1/4) :
    ∀ j ∈ rankBand J,
      |b.W j/b'.W j-1| ≤
        (3*D+2*(100*C*D+(4*C^2+200*C)*D))*(lam^2/K) +
        2*(C+(4*C^2+200*C))*(lam*|(j:ℝ)|/K) := by
  let S := rankBand J
  let x := (b.m:ℝ)-b'.m
  let y := (b'.N:ℝ)-b.N
  let R (j : ℤ) := b.W j/b'.W j
  let A := Real.log (R 1/R 0)
  let B := x/m₁+y/m₂
  let L := x/m₁^2+y/m₂^2
  let T := (B+B)^2+L
  let X := ∑ j ∈ S, b'.W j*(j:ℝ)
  let V := ∑ j ∈ S, b'.W j*(j:ℝ)^2
  let η := |A| * |X| + T*V
  have hL₀ : 0 < lam := (by norm_num : (0:ℝ) < 1/100).trans_le hlam
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast hInside)
  have hy : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast hOutside)
  have hB : 0 ≤ B := add_nonneg (div_nonneg hx h₁.le) (div_nonneg hy h₂.le)
  have hL : 0 ≤ L := add_nonneg (div_nonneg hx (sq_nonneg _)) (div_nonneg hy (sq_nonneg _))
  have hL' : L ≤ (200*C)*(lam/K)^2 := by
    have hh₁ : x/m₁^2 ≤ (x/m₁)*(2/K) := by
      rw [pow_two,← div_div]
      exact (div_le_div_of_nonneg_left (div_nonneg hx h₁.le) (by positivity : 0 < K/2)
        hK₁).trans_eq (by ring)
    have hh₂ : y/m₂^2 ≤ (y/m₂)*(2/K) := by
      rw [pow_two,← div_div]
      exact (div_le_div_of_nonneg_left (div_nonneg hy h₂.le) (by positivity : 0 < K/2)
        hK₂).trans_eq (by ring)
    change B ≤ _ at hGeom
    have hh : L ≤ B*(2/K) := by dsimp [L,B]; nlinarith only [hh₁,hh₂]
    have hLast : (C*lam/K)*(2/K) ≤ (200*C)*(lam/K)^2 := by
      have hz := mul_le_mul_of_nonneg_left hlam
        (show 0 ≤ 200*C*lam/K^2 by positivity)
      convert hz using 1 <;> ring
    exact hh.trans ((mul_le_mul_of_nonneg_right hGeom (by positivity)).trans hLast)
  have hZero : |(0:ℤ)| ≤ J := by simp
  have hOne : |(1:ℤ)| ≤ J := by exact_mod_cast Nat.succ_le_iff.mpr hJ
  have hbase := hBases 0 hZero
  simp only [Int.cast_zero,sub_zero,add_zero] at hbase
  have hA : |A| ≤ B := hypergeometric_central_slope_bound b b' hd hK hm hm' hk hInside hOutside
    (hRanks 0 hZero) (hRanks 1 hOne) m₁ m₂ h₁ h₂ hbase.1 hbase.2
  have hV : 0 ≤ V := sum_nonneg (fun j _ => mul_nonneg
    (by unfold Split.W; positivity) (sq_nonneg _))
  have hConst : C*D/lam ≤ 100*C*D := by
    apply (div_le_iff₀ hL₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlam (show 0 ≤ 100*C*D by positivity)]
  intro j hj
  have hj' : |(j:ℝ)| ≤ J := by
    have hh := abs_le.mpr (mem_Icc.mp hj)
    exact_mod_cast hh
  have hh := central_rank_likelihood_scale K lam B L J C (200*C) D X V hKK hL₀
    hB hL hBand hC.le (by positivity) hV hGeom hL' hSecond hFirst e A j he₁ hA hj'
  change η ≤ _ ∧ 3*e+2*η+2*(|A| * |(j:ℝ)| + T*(j:ℝ)^2) ≤ _ at hh
  have hη : η ≤ (100*C*D+(4*C^2+200*C)*D)*(lam^2/K) :=
    hh.1.trans (mul_le_mul_of_nonneg_right (add_le_add_left hConst _) (by positivity))
  have hNorm' : e+η ≤ 1/4 := by nlinarith only [he₁,hη,hNorm]
  have hSmall' : (B+B)*(J:ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (add_le_add hGeom hGeom) (show (0:ℝ) ≤ J by positivity)
    nlinarith only [h,hSmall]
  have h := hypergeometric_central_likelihood b b' hd hK hm hm' hk hJ h₁ h₂ he
    hInside hOutside hJ₁ hJ₂ hRanks hBases hMass hMass' hSmall' hNorm'
  have h' := h.2 j hj
  change |R j-1| ≤ 3*e+2*η+2*(|A| * |(j:ℝ)| +T*(j:ℝ)^2) at h'
  refine (h'.trans hh.2).trans ?_
  have hP := mul_le_mul_of_nonneg_right hConst (show 0 ≤ lam^2/K by positivity)
  nlinarith only [hP]

end Window.Location
