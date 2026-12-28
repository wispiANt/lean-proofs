module

-- Adapted from erdos-frankl-cross EF.Bias (Apache-2.0). Local imports and reduced scope.
public import FixedProof.Many.Single

@[expose] public section

open Finset
namespace MEF
variable {n r t l : ℕ} {p : ℝ}

theorem measure_dual (hp : 0 < p) (F : Family n) :
    μ p F = p^n * weight (odds p) (dual F) := by
  unfold μ weight dual
  rw [sum_image (fun X _ Y _ he => by
    simpa using congrArg (fun Z : PointSet n => Zᶜ) he), mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [card_compl, Fintype.card_fin, odds, div_pow]
  conv_rhs =>
    lhs
    rw [← Nat.add_sub_of_le (card_finset_fin_le X), pow_add]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

theorem Block.measure {F : Fin r → Family n} (hb : Block t l F) (hr : 0 < r)
    (hl : l ≤ n) (hp : 0 < p) :
    (∏ i, μ p (F i)) = p^(n*r) * score (odds p) r n t l := by
  obtain ⟨C,hc,a,ha,hf⟩ := hb
  simp_rw [hf,measure_dual hp,dual_omissions]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    weight_product _ hr hl hc ha]

theorem Shape.measure {F : Family n} {a : ℕ} (hs : Shape r t a F) (hp : 0 < p) :
    μ p F = p^n * single (odds p) r n t a := by rw [measure_dual hp,hs.weight]

end MEF
