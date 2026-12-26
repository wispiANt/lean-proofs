module

public import CancellativeFive.OutsideLink
public import CancellativeFive.Covariance
public import CancellativeFive.ThirdMoment
public import CancellativeFive.Constrained

@[expose] public section

namespace CancellativeFive.Weighted
open Finset Signs

theorem local_seventeen : LocalGap (379/400) 17 := by
  intro V _ _ H hc hu h6 ht x hx pos _ hm
  by_contra! hl
  have hp : 0 < poly H x := by linarith
  have hL : L ≤ poly H x := by unfold L; linarith
  let s := ∑ i, x i^2
  let r := ∑ i, x i^3
  have hs : 1/17 ≤ s := by
    have h := sq_ge hx
    have h' : ((supp x).card : ℝ) ≤ 17 := by exact_mod_cast (card_le_univ _).trans ht
    have h0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    unfold s at *
    linarith only [h,mul_le_mul_of_nonneg_right h' h0]
  have hmean := weighted_mean hc hx pos hp hm (s := s) rfl
  have hvar := weighted_var hc hx pos hp hm (s := s) (r := r) rfl rfl
  have hs' : s ≤ 174/1000 := by
    have h := avgE_mono hx.1 hp (fun E he => (local_edge_mass hc hu h6 hx pos hm hl E he).le)
    rw [hmean,avgE_const hp] at h
    linarith
  have hr : s^2 ≤ r := by
    apply sub_nonneg.mp
    rw [← centered_square hx (s := s) (r := r) rfl rfl]
    exact sum_nonneg fun i _ => mul_nonneg (hx.1 i) (sq_nonneg _)
  obtain ⟨h1,h2⟩ := third_moment17 hc hu hx pos hm hL ht
  obtain ⟨_,n2,n3⟩ := newton univ x
  rw [hx.2] at n2 n3
  have he2 : e2 s = esym univ 2 x := by unfold e2 s; linarith only [n2]
  have he3 : e3 s r = esym univ 3 x := by unfold e3 s r; linarith only [n3]
  have z (k : ℕ) : 0 ≤ esym univ k x := sum_nonneg fun _ _ => prod_nonneg fun i _ => hx.1 i
  refine exclude17 s r hs hs' hr ?_ ?_ h1 h2
  · unfold G μ v
    rw [he2,he3]
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (z 3))
      (degree_moment_G hc hu pos hx.2 hp hmean hvar)
  · intro hsmall
    have hh : 0 < 1-2*(5*s) := by linarith
    unfold J μ v
    rw [he2,he3,show Signs.h s = 1-2*(5*s) by unfold Signs.h; ring]
    refine le_trans ?_ ((degree_cov_lower hc hu pos hp hmean hvar hh).trans
      ((div_le_div_of_nonneg_right (eight_summed hc hu hx) hp.le).trans
      (cov_upper hc hx pos hp hm (s := s) (r := r) rfl rfl hsmall)))
    exact sub_le_sub (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (z 2))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (z 3))) le_rfl

end CancellativeFive.Weighted
