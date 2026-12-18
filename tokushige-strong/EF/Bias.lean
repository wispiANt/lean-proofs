module

public import EF.Single

@[expose] public section

open Finset
namespace EF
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

theorem biased_attainment (hr : 0 < r) (ht : t ≤ n) (hp : 0 < p) :
    ∃ F : Fin r → Family n, Cross t F ∧
      (∏ i, μ p (F i)) = p^(n*r) * best (n-t) (score (odds p) r n t) := by
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup' (s := range (n-t+1)) ⟨0,by simp⟩
    (score (odds p) r n t)
  obtain ⟨F,hb⟩ := block_exists hr n t l
  rw [mem_range] at hl
  refine ⟨F,hb.cross ht (by omega),?_⟩
  rw [hb.measure hr (by omega) hp,best,he]

theorem biased_single_attainment (hr : 0 < r) (ht : t ≤ n) (hp : 0 < p) :
    ∃ F : Family n, Cross t (fun _ : Fin r => F) ∧
      μ p F = p^n * best ((n-t)/r) (single (odds p) r n t) := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup' (s := range ((n-t)/r+1)) ⟨0,by simp⟩
    (single (odds p) r n t)
  have hb := (Nat.le_div_iff_mul_le hr).mp (Nat.lt_succ_iff.mp (mem_range.mp ha))
  rw [Nat.mul_comm] at hb
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq
    (show t+r*a ≤ (univ : PointSet n).card by simp only [card_univ,Fintype.card_fin]; omega)
  have hs : Shape r t a (omissions C a) := ⟨C,hc,rfl⟩
  refine ⟨_,hs.cross ht,?_⟩
  rw [hs.measure hp,best,he]
end EF
