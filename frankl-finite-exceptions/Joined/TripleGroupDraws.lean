module

public import Joined.TripleDrawScale
public import Joined.TripleGroupSizes
public import Joined.TripleUniformMerger

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_group_draws {α β : Type*} [Fintype α] [Fintype β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (c : α → ℝ) (d : β → ℝ)
    (r t u P m J V T K a b₁ b₂ τ τ₁ τ₂ : ℝ) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hx : TripleGroupSize (Fintype.card α) A.card C.card r t P J m)
    (hy : TripleGroupSize (Fintype.card β) B.card D.card r u P J m)
    (hz : ∀ z ∈ Icc (l+l) (h+h), |(z:ℝ)| ≤ t/4 ∧ |(z:ℝ)| ≤ u/4)
    (hV : 1 ≤ V) (hT : 24*V ≤ T) (hK : 1+T ≤ K) (hk : 120*V*J ≤ K)
    (ha : |a| ≤ 2) (hb : a*(m/(m+1)) = 1) (hb₁ : 1/(r-m) = b₁) (hb₂ : m/(r-1) = b₂)
    (ht : 0 ≤ τ) (ht₁ : 0 ≤ τ₁) (ht₂ : 0 ≤ τ₂) :
    let W := t/Fintype.card α * (∑ x, c x^2)/P^2 + u/Fintype.card β * (∑ x, d x^2)/P^2
    W ≤ V → m*(1-m/(m+1))*a^2*W = τ^2 → (1-1/(r-m))*W = τ₁^2 →
    m*(1-m/(r-1))*W = τ₂^2 → TripleDraws A C B D l h c d P T K a b₁ b₂ τ τ₁ τ₂ := by
  intro W hw hτ hτ₁ hτ₂
  have hx' := hx
  simp only [TripleGroupSize,Nat.cast_ofNat] at hx'
  obtain ⟨_,hr,hJ,hP,hpt,_⟩ := hx'
  have hP' : 0 < P := by linarith
  have hK' : 0 < K := by linarith
  have ht' : 0 < t := by linarith
  have hu' : 0 < u := hP'.trans_le hy.2.2.2.2.1
  have hm₀ : 0 < m := by linarith
  have hrm : 0 < r-m := by linarith
  have hr' : 0 < r-1 := by linarith
  have h₀ : 1/P ≤ J/P := by gcongr
  have h₁ : (1+T)/P ≤ K/P := by gcongr
  have h₂ : 120*V*(J/P) ≤ K/P := by rw [← mul_div_assoc]; gcongr
  have hw' : t/(univ : Finset α).card * (∑ x, c x^2)/P^2 +
      u/(univ : Finset β).card * (∑ x, d x^2)/P^2 = W := by simp [W]
  rw [← card_univ] at hx hy
  have hx₀ := (triple_group_sizes _ _ _ r t P J m hm hm' hx 0 (by simp; positivity)).2
  have hy₀ := (triple_group_sizes _ _ _ r u P J m hm hm' hy 0 (by simp; positivity)).2
  simp only [card_univ] at hx₀ hy₀
  refine ⟨?_,?_,?_⟩
  · intro z hz'
    let e := P/P^2 + (1/P+(1+z.natAbs)/P^2)*P/P
    have hE : 1/P ≤ e := by
      unfold e
      rw [show P/P^2 = 1/P by field_simp]
      exact le_add_of_nonneg_right (by positivity)
    have he : 0 < e := lt_of_lt_of_le (by positivity) hE
    have h₀' : 1/P ≤ J*e := hE.trans (le_mul_of_one_le_left he.le hJ)
    have h₁' : (1+T)/P ≤ K*e := h₁.trans (by rw [div_eq_mul_one_div]; gcongr)
    have h₂' : 120*V*(J*e) ≤ K*e := by rw [← mul_assoc]; gcongr
    have ha' := (triple_group_sizes _ _ _ r t P J m hm hm' hx z (hz z hz').1).1
    have hb' := (triple_group_sizes _ _ _ r u P J m hm hm' hy (-z)
      (by rw [Int.cast_neg,abs_neg]; exact (hz z hz').2)).1
    rw [Int.natAbs_neg,← sub_eq_add_neg] at hb'
    exact triple_draw_scale univ univ c d _ _ _ _ t u P m (m/(m+1)) (J*e) a 1 V T (K*e) τ
      ha' hb' hm₀.le hm' (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      h₀' ha hb hV hT h₁' h₂' ht (hw'.trans_le hw) (by rw [hw']; exact hτ)
  · exact triple_draw_scale univ univ c d _ _ _ _ t u P 1 (1/(r-m)) (J/P) 1 b₁ V T (K/P) τ₁
      (by rw [card_univ]; exact hx₀.1) (by rw [card_univ]; exact hy₀.1)
      zero_le_one (by norm_num) (by positivity) ((div_le_one hrm).mpr (by linarith))
      h₀ (by norm_num) (by rw [one_mul,hb₁]) hV hT h₁ h₂ ht₁ (hw'.trans_le hw)
      (by rw [hw',one_mul,one_pow,mul_one]; exact hτ₁)
  · exact triple_draw_scale univ univ c d _ _ _ _ t u P m (m/(r-1)) (J/P) 1 b₂ V T (K/P) τ₂
      (by rw [card_univ]; exact hx₀.2) (by rw [card_univ]; exact hy₀.2)
      hm₀.le hm' (by positivity) ((div_le_one hr').mpr (by linarith))
      h₀ (by norm_num) (by rw [one_mul,hb₂]) hV hT h₁ h₂ ht₂ (hw'.trans_le hw)
      (by rw [hw',one_pow,mul_one]; exact hτ₂)

end Window.Pairs
