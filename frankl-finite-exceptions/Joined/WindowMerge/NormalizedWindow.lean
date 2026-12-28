module

public import Joined.WindowMerge.MergeScales

@[expose] public section

namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
set_option maxHeartbeats 900000 in
theorem normalized_merge_window {Λ : Type*} [Fintype Λ] (v : Λ → ℝ)
    (d τ C R γ m l l₁ l₂ : ℝ) (hd : 0 < d) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hN : 2 ≤ Fintype.card Λ) (hv : ∀ x, |v x| ≤ τ)
    (hn : d*∑ x, (v x)^2 = (Fintype.card Λ:ℝ)-1)
    (hC : 0 < C) (hR : 0 ≤ R) (hγ : 0 < γ) (hm : 1 ≤ m)
    (hl : γ*(m*d) ≤ l) (hl₁ : γ*(m*d) ≤ l₁) (hl₂ : γ*(m*d) ≤ l₂)
    (hsmall : 1000*C*(τ*R) ≤ γ) :
    let κ := d/l
    let σ := 2*τ
    let D := C*m*R
    0 < σ ∧ (∀ i j, |v i-v j| ≤ σ) ∧ 1/(2*(m*d)) ≤ τ/m ∧
    320*κ ≤ (320/γ)/m ∧
    (∀ s t : ℝ, |s| ≤ D → |t| ≤ D →
      κ*(|s|+|t|)*(2*τ) ≤ 3/100 ∧ |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l/18 ∧
      |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l₁/18 ∧ |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l₂/18) ∧
    (∀ x y z : Λ, 0 ≤ 1-κ*D*(max (v x-v y) 0+max (v y-v z) 0)-
      κ*(- -D)*(max (v y-v x) 0+max (v z-v y) 0)) := by
  intro κ σ D
  have hN' : (2:ℝ) ≤ Fintype.card Λ := by exact_mod_cast hN
  have hsum : ∑ x, (v x)^2 ≤ (Fintype.card Λ:ℝ)*τ := by
    calc
      _ ≤ ∑ _ : Λ, τ := by
        apply Finset.sum_le_sum
        intro x _
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hv x) 2).trans (by nlinarith)
      _ = _ := by simp
  have hmin : 1 ≤ 2*d*τ := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < Fintype.card Λ)
    linarith only [hN',hn,mul_le_mul_of_nonneg_left hsum hd.le]
  have hτ : 0 < τ := lt_of_le_of_ne ht (by intro h; rw [← h] at hmin; linarith)
  have hm' : 0 < m := by linarith
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hD : 0 ≤ D := by unfold D; positivity
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hdiff (i j) : |v i-v j| ≤ σ :=
    (abs_sub _ _).trans (by unfold σ; linarith only [hv i,hv j])
  have hnum : σ*d*(D+D) ≤ γ*(m*d)/100 := by
    unfold σ D
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ m*d),
      show 0 ≤ C*τ*R*m*d by positivity]
  have hbound : κ*(D+D)*σ ≤ 1/100 := by
    unfold κ
    field_simp
    linarith only [hnum,hl]
  refine ⟨hσ,hdiff,?_,?_,?_,?_⟩
  · field_simp
    linarith only [hmin]
  · unfold κ
    field_simp
    linarith only [hl]
  · intro s t hs ht
    have h : κ*(|s|+|t|)*σ ≤ 1/100 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hs ht) hκ) hσ.le).trans hbound
    have he : -l*κ = -d := by unfold κ; field_simp
    rw [he,abs_mul,abs_mul σ,abs_of_pos hσ,abs_mul,abs_mul (-d),abs_neg,abs_of_pos hd]
    have hb := mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity : 0 ≤ σ*d)
    exact ⟨h.trans (by norm_num),by linarith only [hb,hnum,hl,hl'],
      by linarith only [hb,hnum,hl₁,show 0 ≤ γ*(m*d) by positivity],
      by linarith only [hb,hnum,hl₂,show 0 ≤ γ*(m*d) by positivity]⟩
  · intro x y z
    rw [neg_neg]
    have hh (i j k : Λ) : κ*D*(max (v i-v j) 0+max (v j-v k) 0) ≤ 1/100 := by
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (max_le (le_abs_self _ |>.trans (hdiff i j)) hσ.le)
        (max_le (le_abs_self _ |>.trans (hdiff j k)) hσ.le)) (mul_nonneg hκ hD)).trans ?_
      linarith only [hbound]
    rw [add_comm (max (v y-v x) 0)]
    linarith only [hh x y z,hh z y x]
end WindowMerge
