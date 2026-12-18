module

public import EF.WeightedDiagonal

@[expose] public section
open Finset
namespace EF.Weighted

theorem biased_of_goal (hc : ∀ (q : ℝ), 1 ≤ q → ∀ r n t, 3 ≤ r → 1 ≤ t → t ≤ n →
    Goal q r n t) : BiasedTheorem := by
  intro r n t hr ht hn p hp hu
  have hw := odds_ge_one hp hu
  have hq : 0 < odds p := by linarith
  have hrp : 0 < r := by omega
  constructor
  · intro F hf
    let H := fun i => dual (F i)
    have hb : UnionBound (n-t) H := (cross_iff hn _).mp hf
    have goal := hc _ hw r n t hr ht hn
    have le := upper hq hrp goal hb
    have e : (∏ i, μ p (F i)) = p^(n*r)*N (odds p) H := by
      simp_rw [measure_dual hp]
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
      rfl
    refine ⟨e.trans_le (mul_le_mul_of_nonneg_left le (by positivity)),?_,?_⟩
    · intro he
      have eq := mul_left_cancel₀ (by positivity : p^(n*r) ≠ 0) (e.symm.trans he)
      have b := (exact_cover hq hrp eq.ge (all_cover hq goal hb eq.ge)).2
      simpa only [H,dual_dual] using b
    rintro ⟨l,hl,he,hbl⟩
    rw [hbl.measure hrp (by omega) hp,he]
  intro F hf
  have h := single_of_goal hr ht hn hw (fun m hm => hc _ hw r m t hr ht hm) F hf
  rw [measure_dual hp,mul_le_mul_iff_right₀ (by positivity : 0 < p^n),
    mul_right_inj' (by positivity : p^n ≠ 0)]
  exact h

end EF.Weighted
