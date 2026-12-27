module

public import TailLeft

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
variable {r : ℕ} {L : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
include hr hl he

lemma delta_bound : initial r (3/8) (tailE r) L (0.8/L) 0 ≤ 0.3/L := by
  have hL : 0 < L := by linarith
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hz : 81/(4*(r:ℝ)) ≤ 0.001 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply le_of_mul_le_mul_left _ hn
  refine (strip_x hr hl he (show (3/8:ℝ) ∈ Ico (3/8:ℝ) (1/2) by constructor <;> norm_num)).2.trans ?_
  rw [Nat.cast_sub (by omega),Nat.cast_one,← mul_div_assoc _ (0.3:ℝ),le_div_iff₀ hL]
  have hb := phi_cap hl he (by norm_num : (3/8:ℝ) ≤ 1/2)
  nlinarith only [he,hl,mul_le_mul_of_nonneg_right hz hL.le,
    mul_le_mul_of_nonneg_right hb hL.le,mul_le_mul_of_nonneg_right hl hL.le]

theorem knots : Knots r (3/8) (tailE r) L (0.8/L) 0 := by
  have hL : 0 < L := by linarith
  have hn : (↑(r-1:ℕ):ℝ) = L^2-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,he]
  have hc := (join hl).2
  have hc' := (join hl).1
  refine ⟨by omega,⟨by norm_num,by linarith⟩,tailE_mem hr,hL,cj hl,
    ⟨le_rfl,div_nonneg (by positivity) (by nlinarith)⟩,?_,?_,?_,?_,?_⟩
  · rw [tailE_slope hr,hn]; nlinarith
  · rw [hn,add_max, max_lt_iff]
    refine ⟨by nlinarith,?_⟩
    have hb : 2*r*(0.8/L) = 1.6*L := by rw [← he]; field_simp; ring
    rw [hb]
    have ha : 1.6*L/(1+0.8/L) ≤ 1.6*L :=
      div_le_self (by positivity) (by linarith)
    nlinarith
  · exact (delta_bound hr hl he).trans ((div_le_iff₀ hL).mpr (by linarith))
  · intro v hv
    dsimp only
    rw [phiP,ite_eq_left (by linarith [hv.2] : v < (1-0.8/L)/2),mul_zero,zero_mul,add_zero]
    have hd := (strip_x hr hl he (show (3/8:ℝ) ∈ Ico (3/8:ℝ) (1/2) by constructor <;> norm_num)).1
    have hv0 := hv.1
    have hv1 : 0 < 1-v := by linarith [hv.2]
    positivity
  · intro v hv
    let u := (logStrip r (tailE r) L v + phi r (0.8/L) 0 v)/(↑(r-1:ℕ):ℝ)
    refine le_trans (b := u) (by change 1-exp (-u) ≤ u; linarith only [add_one_le_exp (-u)]) ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hP := (phiP_left r (cj hl) (le_refl (0:ℝ)) ⟨by linarith [hv.1],hv.2⟩).2
    nlinarith [hv.2,(gap_left hr hl he hv).2,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-v by linarith [hv.2]) hP]

end TwoColours.Tail
