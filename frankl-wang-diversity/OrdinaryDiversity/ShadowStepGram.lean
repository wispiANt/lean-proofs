module

public import OrdinaryDiversity.ShadowStep

@[expose] public section

open Finset
namespace FranklWang.ShadowStep
variable {ι α : Type} {s : Finset ι} {F : Finset α} {w f g : α → ℝ}
variable {X : ι → α → ℝ} {v : ι → ℝ}
variable {m p u M σ e₁ e₂ ik b δ R : ℝ}

/-- Weighted second moment. On a layer of size N take the constant weight 1/N. -/
def pair (F : Finset α) (w f g : α → ℝ) := ∑ y ∈ F, w y * (f y * g y)

theorem pair_sub (c : ℝ) :
    pair F w (fun y => f y-c*g y) (fun y => f y-c*g y) =
    pair F w f f - 2*c*pair F w f g + c^2 * pair F w g g := by
  unfold pair
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  ring

theorem pair_lincomb :
    pair F w f (fun y => ∑ i ∈ s, v i * X i y) =
      ∑ i ∈ s, v i * pair F w f (X i) := by
  unfold pair
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

theorem pair_comm : pair F w f g = pair F w g f := by
  unfold pair
  apply sum_congr rfl
  intro y _
  rw [mul_comm (f y)]

theorem gram_bound [DecidableEq ι] {d t : ℝ}
    (hw : ∀ y ∈ F, 0 ≤ w y) (hd : 0 < d)
    (gram : ∀ i ∈ s, ∀ j ∈ s, pair F w (X i) (X j) = t + if i = j then d else 0)
    (hv : ∀ i ∈ s, pair F w f (X i) = v i) (hv0 : ∑ i ∈ s, v i = 0) :
    (∑ i ∈ s, (v i)^2) ≤ d * pair F w f f := by
  let z : α → ℝ := fun y => ∑ i ∈ s, v i * X i y
  have h₁ : pair F w f z = ∑ i ∈ s, (v i)^2 := by
    rw [show z = _ from rfl,pair_lincomb]
    apply sum_congr rfl
    intro i hi
    rw [hv i hi,sq]
  have h₂ (i) (hi : i ∈ s) : pair F w z (X i) = v i*d := by
    rw [pair_comm]
    unfold z
    rw [pair_lincomb]
    calc
      _ = ∑ j ∈ s, (v j*t + if i = j then v j*d else 0) := by
        apply sum_congr rfl
        intro j hj
        rw [gram i hi j hj,mul_add]
        split <;> simp
      _ = _ := by rw [sum_add_distrib,← sum_mul,hv0,zero_mul,zero_add]; simp [hi]
  have h₃ : pair F w z z = (∑ i ∈ s, (v i)^2)*d := by
    rw [pair_lincomb,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [h₂ i hi]
    ring
  have h₄ : 0 ≤ pair F w (fun y => z y-d*f y) (fun y => z y-d*f y) :=
    sum_nonneg fun y hy => mul_nonneg (hw y hy) (mul_self_nonneg _)
  rw [pair_sub,pair_comm (f := z) (g := f),h₁,h₃] at h₄
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₄]

/-- Remove the residual component along the target indicator, then apply
the point Gram bound. The raw moments in the hypotheses are those of f
(the residual), g (the target indicator), X (the point indicators). -/
theorem input_of_moments [DecidableEq ι] {h a : ι → ℝ}
    (q : Params m p u M σ e₁ e₂ ik) (hs : (s.card : ℝ) = m)
    (hb : b ≤ 1/2) (hd : 0 ≤ δ) (hp : 0 < b+δ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha0 : ∑ i ∈ s, a i = m*δ) (hh0 : ∑ i ∈ s, h i = 0)
    (spec : energy e₁ e₂ b ≤ M*(δ-R) + σ*∑ i ∈ s, (h i)^2)
    (hm : 1 < m) (hw : ∀ y ∈ F, 0 ≤ w y)
    (hf : pair F w f f = R) (hfg : pair F w f g = δ)
    (hg : pair F w g g = b+δ)
    (hfX : ∀ i ∈ s, pair F w f (X i) = u*a i - p*h i)
    (hgX : ∀ i ∈ s, pair F w g (X i) = u*(b-p*h i+a i))
    (gram : ∀ i ∈ s, ∀ j ∈ s,
       pair F w (X i) (X j) = if i = j then u else u*(m*u-1)/(m-1)) :
    Input s h a m p u M σ e₁ e₂ b δ R (R-δ^2/(b+δ)) := by
  refine ⟨hs,hb,hd,ha,ha0,hh0,spec,by ring,?_⟩
  let z : α → ℝ := fun y => f y-δ/(b+δ)*g y
  let v : ι → ℝ := fun i => u*a i-p*h i-δ/(b+δ)*u*(b-p*h i+a i)
  let d := m*u*(1-u)/(m-1)
  have hm1 := sub_pos.mpr hm
  have hu1 := sub_pos.mpr q.hu'
  have hu := q.hu
  have hmp := q.hm
  have pd : 0 < d := by unfold d; positivity
  have gram' (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      pair F w (X i) (X j) = u*(m*u-1)/(m-1) + if i = j then d else 0 := by
    rw [gram i hi j hj]
    split
    · unfold d; field_simp; ring
    ring
  have hv (i) (hi : i ∈ s) : pair F w z (X i) = v i := by
    have he : pair F w z (X i) = pair F w f (X i) - δ/(b+δ)*pair F w g (X i) := by
      unfold pair z
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      ring
    rw [he,hfX i hi,hgX i hi]
    unfold v
    ring
  have hv0 : ∑ i ∈ s, v i = 0 := by
    unfold v
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_add_distrib,sum_sub_distrib,← mul_sum,ha0,hh0,sum_const,nsmul_eq_mul,hs]
    field_simp
    ring
  have hz : pair F w z z = R-δ^2/(b+δ) := by
    unfold z
    rw [pair_sub,hf,hfg,hg]
    field_simp
    ring
  have gbound := gram_bound hw pd gram' hv hv0
  rw [hz] at gbound
  have eq : (m-1)*(M/m)/(u*(1-u)) * d = M := by unfold d; field_simp
  have hM := q.hM
  have hh := mul_le_mul_of_nonneg_left gbound
    (show 0 ≤ (m-1)*(M/m)/(u*(1-u)) by positivity)
  rw [← mul_assoc _ d,eq] at hh
  exact hh

end FranklWang.ShadowStep
