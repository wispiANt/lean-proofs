module

public import Shift

@[expose] public section

noncomputable section
open Finset TwoColours
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cs {a : I → ℝ} (ha : ∀ i, |a i| ≤ 1) (f g : Cube I → ℝ) :
    expect a (fun x => f x*g x) ^ 2 ≤
      expect a (fun x => f x ^ 2) * expect a (fun x => g x ^ 2) := by
  have h := mass_nonneg (curve a) 0 (by simpa [curve] using ha)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (h i) (sq_nonneg _)) (fun i _ => mul_nonneg (h i) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

lemma combine {v M d t A B : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : v^2 * (d+|t|)^8 ≤ A * (M * (d+|t|)^2)^2 * (B*d^8)) :
    v ≤ Real.sqrt (A*B) * (M*d^2) * kernel d t := by
  have hp : 0 < d+|t| := by positivity
  apply le_of_sq_le_sq _ (by unfold kernel; positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hA hB)]
  unfold kernel
  rw [div_pow,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hp 4)).mp
  linarith only [h]

variable (r : ℕ) (H : Family I)

theorem scale_eq (hm : H.Nonempty) : scale H = H.card * width H ^ 2 := by
  have h : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr hm
  unfold scale width
  rw [div_pow,Real.sq_sqrt (show 0 ≤ Dsq H from sum_nonneg fun _ _ => sq_nonneg _)]
  field_simp

theorem D_eq (hm : H.Nonempty) : Dsq H = (H.card * width H)^2 := by
  have h : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr hm
  unfold width
  rw [mul_div_cancel₀ _ h.ne',Real.sq_sqrt (show 0 ≤ Dsq H from sum_nonneg fun _ _ => sq_nonneg _)]

theorem width_pos (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty) :
    0 < width H := by
  have := card_pos.mpr hm
  exact div_pos (Real.sqrt_pos_of_pos (dpos r H hr hu hm)) (by positivity)

def constantK (k : ℝ) : ℝ :=
  (4*big r*r*r)^2 + ((4*big r*r)^2 + (4*big r)^2*(4*k))

theorem localized_K (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    {k t : ℝ} (hk : 0 < k) (hw : Wsq H ≤ k * scale H ^ 2) (ht : |t| ≤ 1) :
    common t (fun x => K r H x ^ 2) ≤ constantK r k * (H.card * (width H + |t|)^2)^2 := by
  have hd := width_pos r H hr hu hm
  have h₁ : |t| ≤ width H + |t| := le_add_of_nonneg_left hd.le
  have h₂ : width H ≤ width H + |t| := le_add_of_nonneg_right (abs_nonneg _)
  have h₃ : Wsq H ≤ k * (H.card * (width H + |t|)^2)^2 := by
    rw [scale_eq H hm] at hw
    exact hw.trans (by gcongr)
  have h₄ : |t| * width H ≤ (width H + |t|)^2 := by
    rw [sq]
    exact mul_le_mul h₁ h₂ hd.le (by positivity)
  apply (second_K r H hr hu ht).trans
  unfold constantK
  rw [add_mul,add_mul ((4*big r*r)^2)]
  apply add_le_add
  · rw [← mul_pow,← sq_abs t]
    have := big_pos r
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) h₁ 2)
      (show 0 ≤ 4*big r*r*r*H.card by positivity)]
  · apply add_le_add
    · rw [D_eq H hm,← mul_pow,← mul_pow]
      have := big_pos r
      apply pow_le_pow_left₀ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 4*big r*r*H.card by positivity)]
    · linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (4*big r))]

theorem higher_done (hr : 4 ≤ r) : HigherBound r := by
  apply higher_of_local r hr
  intro k hk
  have hb := big_pos r
  have ht' := tailPositive r
  have hK : 0 < constantK r k := by unfold constantK; positivity
  refine ⟨Real.sqrt (constantK r k * tailConstant r),by positivity,?_⟩
  intro I _ _ H hu hm hw s t hs hst ht
  rw [scale_eq H hm, err_higher]
  have hd := width_pos r H hr hu hm
  apply combine hd (by positivity) hK.le ht'.le
  have h := cs (a := fun _ : I => t) (fun _ => ht) (K r H) (mismatch r H s)
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [mul_assoc]
  have nn : 0 ≤ common t (fun x => mismatch r H s x ^ 2) :=
    (exp_const (fun _ : I => t) 0).symm.le.trans (exp_le (fun _ => ht) fun _ => sq_nonneg _)
  exact mul_le_mul (localized_K r H hr hu hm hk hw ht) (tail r H hr hu hm s t hs hst ht)
    (mul_nonneg nn (by positivity)) (by positivity)

end ExactSplit
