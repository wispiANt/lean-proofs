module

public import Chord.FirstLevelContact
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Set

namespace Chord

theorem chord_variance_segment {G D : ℝ → ℝ} {u v m : ℝ}
    (hu : 5/6 ≤ u) (hm : m ∈ Icc 0 (1/2)) (hD : ∀ t ∈ Icc u v, HasDerivAt G (D t) t)
    (hleft : (1+G u)*(1-m)+(109/100)*m^2 ≤ u) (hright : G v ≤ 138/125)
    (hcapDerivative : ∀ t ∈ Icc u v, G t = 28/25 → 0 < D t)
    (hlowDerivative : ∀ t ∈ Icc u v, G t < (2-m)/3 → D t ≤ 0)
    (hupperDerivative : ∀ t ∈ Icc u v, G t ∈ Icc ((2-m)/3) (28/25) →
      (1+G t)*(1-m)+(109/100)*m^2 ≤ t → t*D t ≤ 2/5) :
    ∀ t ∈ Icc u v, G t ≤ 28/25 ∧ (1+G t)*(1-m)+(109/100)*m^2 ≤ t := by
  let F (r : ℝ) := G (v-r)
  have hseg (t : ℝ) (ht : t ∈ Icc 0 (v-u)) : v-t ∈ Icc u v :=
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hF (t : ℝ) (ht : t ∈ Icc 0 (v-u)) : HasDerivAt F (-(D (v-t))) t := by
    have hi : HasDerivAt (fun r : ℝ => v-r) (-1) t := (hasDerivAt_id t).const_sub v
    have h := (hD _ (hseg t ht)).comp t hi
    change HasDerivAt F (D (v-t)*(-1)) t at h
    simpa only [mul_neg,mul_one] using h
  have hF_cont : ContinuousOn F (Icc 0 (v-u)) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hF₀ : F 0 ≤ 28/25 := by
    unfold F
    rw [sub_zero]
    linarith only [hright]
  have hFcap : ∀ t ∈ Icc 0 (v-u), F t ≤ 28/25 := by
    apply le_level_on_Icc_of_deriv_neg_at_level hF_cont hF₀
    intro t ht he
    exact ⟨_,neg_lt_zero.mpr (hcapDerivative _ (hseg t ht) he),hF t ht⟩
  have hGcap (t : ℝ) (ht : t ∈ Icc u v) : G t ≤ 28/25 := by
    have h := hFcap (v-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    simpa only [F,sub_sub_cancel] using h
  let H (t : ℝ) := (1+G t)*(1-m)+(109/100)*m^2-t
  have hH (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt H (D t*(1-m)-1) t := by
    have h := ((((hD t ht).const_add 1).mul_const (1-m)).add_const ((109/100)*m^2)).sub
      (hasDerivAt_id t)
    exact h
  have hHcont : ContinuousOn H (Icc u v) :=
    fun t ht => (hH t ht).continuousAt.continuousWithinAt
  have hH₀ : H u ≤ 0 := sub_nonpos.mpr hleft
  have hHcap : ∀ t ∈ Icc u v, H t ≤ 0 := by
    apply le_level_on_Icc_of_deriv_neg_at_level hHcont hH₀
    intro t ht he
    have hμ : 0 ≤ 1-m := by linarith only [hm.2]
    have ht' : 0 < t := by linarith only [hu,ht.1]
    have hd : D t*(1-m) < 1 := by
      by_cases hG : G t < (2-m)/3
      · exact (mul_nonpos_of_nonpos_of_nonneg (hlowDerivative t ht hG) hμ).trans_lt zero_lt_one
      have hcond : (1+G t)*(1-m)+(109/100)*m^2 ≤ t := sub_nonpos.mp he.le
      have hU := hupperDerivative t ht ⟨le_of_not_gt hG,hGcap t ht⟩ hcond
      have hMul : D t ≤ (2/5)/t := (le_div_iff₀ ht').mpr (by linarith only [hU,mul_comm (D t) t])
      have hle : (2/5 : ℝ)/t < 1 := (div_lt_iff₀ ht').mpr (by linarith only [hu,ht.1])
      exact (mul_le_mul_of_nonneg_right hMul hμ).trans_lt
        ((mul_le_of_le_one_right (by positivity) (by linarith only [hm.1])).trans_lt hle)
    exact ⟨_,sub_neg.mpr hd,hH t ht⟩
  exact fun t ht => ⟨hGcap t ht,sub_nonpos.mp (hHcap t ht)⟩

end Chord
