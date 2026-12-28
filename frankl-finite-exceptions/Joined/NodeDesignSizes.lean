module

public import Joined.PairDesignSizes
public import Joined.TripleDesignSizes

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_design_sizes (n r K M x y z : ℕ) (l h : ℤ) (P J W W₀ : ℝ)
    (hr : 16 ≤ r) (hJ : 1 ≤ J) (hP : 32*J ≤ P) (hw : W₀ ≤ P) (h₀ : 0 ≤ W₀) (hrel : W*P^2 ≤ J*W₀*((n:ℝ)/r))
    (hm : 64*J*M ≤ P^2) (hl : |l| ≤ M) (hh : |h| ≤ M)
    (hn : P^2*r ≤ J*n) (hk : |(n:ℝ)-r*K| ≤ r*W)
    (hx : |(x:ℝ)-K| ≤ W) (hy : |(y:ℝ)-K| ≤ W) (hz : |(z:ℝ)-K| ≤ W) :
    let t := (n:ℝ)/r
    PairDesignSizes n x y l h r t P J (2*W₀/P^2) ∧
    TripleDesignSizes n x y z l h r t P (2*J) := by
  intro t
  have hW := (abs_nonneg _).trans hx
  have hp : 0 < P := by linarith
  have hr' : 0 < (r:ℝ) := by positivity
  have he : (n:ℝ) = r*t := by unfold t; rw [mul_div_cancel₀ _ hr'.ne']
  have ht : P^2 ≤ J*t := by
    apply le_of_mul_le_mul_right _ hr'
    rw [mul_assoc, mul_comm t,← he]
    exact hn
  have hpt : P ≤ t := by
    apply le_of_mul_le_mul_left _ (show 0 < J by linarith)
    nlinarith
  have hkt : |(K:ℝ)-t| ≤ W := by
    apply le_of_mul_le_mul_left _ hr'
    rw [← abs_of_pos hr',← abs_mul,mul_sub,← he,abs_sub_comm]
    simpa using hk
  have bound (u : ℕ) (hu : |(u:ℝ)-K| ≤ W) :
      |(u:ℝ)-t| ≤ J*(2*W₀/P^2)*t ∧ |(u:ℝ)-t| ≤ 2*J/P*t := by
    have hb := (abs_sub_le (u:ℝ) K t).trans (add_le_add hu hkt)
    constructor
    · apply hb.trans
      rw [← mul_div_assoc J (2*W₀) (P^2),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      change W*P^2 ≤ J*W₀*t at hrel
      nlinarith only [hrel]
    · apply hb.trans
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      change W*P^2 ≤ J*W₀*t at hrel
      have hu : W*P ≤ J*t := by
        apply le_of_mul_le_mul_right _ hp
        nlinarith only [hrel,mul_le_mul_of_nonneg_right hw (show 0 ≤ J*t by positivity)]
      nlinarith only [hu]
  have clip (i : ℤ) (hi : |i| ≤ M) : 64*J*|(i:ℝ)| ≤ P^2 ∧ |(i:ℝ)| ≤ t/64 := by
    have hi' : |(i:ℝ)| ≤ M := by exact_mod_cast hi
    have hb := (mul_le_mul_of_nonneg_left hi' (show 0 ≤ 64*J by linarith)).trans hm
    exact ⟨hb,by apply le_of_mul_le_mul_left _ (show 0 < J by linarith);linarith⟩
  have hr₁ : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hu : 16*J*(2*W₀/P^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  simp only [PairDesignSizes,TripleDesignSizes,Nat.cast_ofNat]
  exact ⟨⟨he,hr₁,hJ,by linarith,hpt,ht,by positivity,hu,(bound x hx).1,(bound y hy).1,
    (clip l hl).1,(clip h hh).1⟩,⟨he,hr₁,by linarith,by linarith,hpt,by linarith [sq_nonneg P],
    (bound x hx).2,(bound y hy).2,(bound z hz).2,(clip l hl).2,(clip h hh).2⟩⟩

end Window.Pairs
