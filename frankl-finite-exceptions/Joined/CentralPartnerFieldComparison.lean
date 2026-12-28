module

public import Joined.BoundedRankSum
public import Joined.PartnerRankComparison

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The actual conditional partner cutoff has the avoiding field as
its central L² approximation, with the rank costs added over the clip. -/
theorem central_partner_field_comparison :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g),
    let Q (U : Row b.m) (V : Row b.N) :=
      ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
        ((pairAvoidingField f j).value b (rankPairRow b hm (U,V))-
          (pairAvoidingField f j).center)
    Real.sqrt (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
      (centralPartnerCutoffMean f U V-Q U V)^2) ≤ 2*C*(M : ℝ)^2/min b.K b.g := by
  obtain ⟨K₀,C,hC,H⟩ := central_partner_rank_comparison
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀ Q
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  let E (j : ℤ) (U : Row b.m) (V : Row b.N) :=
    centralPartnerRankMean f j U V-(pairAvoidingField f j).value b (rankPairRow b hm (U,V))
  have hPoint (U : Row b.m) (hU : U ∈ slice b.m b.K) (V : Row b.N) (hV : V ∈ slice b.N b.g) :
      centralPartnerCutoffMean f U V-Q U V = ∑ j ∈ J, E j U V := by
    rw [central_partner_cutoff_rank_sum f hf (by omega) (by omega) U V
      (mem_powersetCard.mp hU).2 (mem_powersetCard.mp hV).2]
    unfold Q
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by
      dsimp only [pairAvoidingField,E]
      ring
  let D : ℝ := C*(M : ℝ)/min b.K b.g
  have hD : 0 ≤ D := by positivity
  have hRank (j : ℤ) (hj : j ∈ J) : (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
      (E j U V)^2) ≤ D^2 := by
    have hJ : |j| ≤ (M : ℤ) := abs_le.mpr ⟨(mem_Ioc.mp hj).1.le,(mem_Ioc.mp hj).2⟩
    have hRe : (↑|j| : ℝ) ≤ M := by exact_mod_cast hJ
    refine (H f hf hm hKM hgM hKi hgi hK₀ j hJ).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRe hC.le) (by positivity)
  have hCard : J.card = 2*M := by rw [Int.card_Ioc]; omega
  have hSum := bounded_rank_sum_l2 (slice b.m b.K) (slice b.N b.g) J E D hD hRank
  rw [show (J.card : ℝ)*D = 2*C*(M : ℝ)^2/min b.K b.g by
    rw [hCard]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold D
    ring] at hSum
  rw [expect_congr rfl (fun U hU => expect_congr rfl (fun V hV => by rw [hPoint U hU V hV]))]
  exact hSum

end WindowRanks
