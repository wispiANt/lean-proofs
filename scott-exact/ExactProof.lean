module

public import Conditional

@[expose] public section

noncomputable section
open Finset TwoColours
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

def lip (r : ℕ) := 2 * big r + |3-(r:ℝ)| * 2^r

lemma lip_pos : 0 < lip r := by
  have := big_pos r
  unfold lip
  positivity

theorem G_grad (hu : ∀ e ∈ H, e.card = r) (i : I) (x : Cube I) :
    |grad i (G r H) x| ≤ lip r * deg H i := by
  have eq : grad i (G r H) x = grad i (K r H) x + (3-r:ℝ) * grad i (oddPart r H) x := by
    unfold grad K
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  unfold lip
  linarith only [K_grad r H hu i x,mul_le_mul_of_nonneg_left (odd_grad r H i x)
    (abs_nonneg (3-r:ℝ))]

theorem G_mean (hu : ∀ e ∈ H, e.card = r) {t : ℝ} (ht : |t| ≤ 1) :
    |common t (G r H)| ≤ |t| * lip r * r * H.card := by
  have h₀ : common 0 (G r H) = 0 := by
    have h := K_zero r H hu
    have v := common_odd r H hu 0
    unfold common K at h
    rw [exp_sub,exp_mul] at h
    simp only [add_zero,sub_zero,sub_self,mul_zero,zero_div] at v
    unfold common at *
    simpa [v] using h
  have h := shift (abs_nonneg t) (G r H) (fun i => lip r * deg H i)
    (fun _ hb i => exp_bound (fun j => (hb j).trans ht) (G_grad r H hu i))
    (fun _ => t) (fun _ => le_rfl)
  rw [h₀,sub_zero,← mul_sum] at h
  apply h.trans
  have := lip_pos r
  linarith only [mul_le_mul_of_nonneg_left (total_deg H hu univ)
    (show 0 ≤ |t| * lip r by positivity)]

def noiseConstant (r : ℕ) := (lip r * r)^2 + (lip r)^2 + (3 * (2:ℝ)^r)^2

theorem meanAbs_second (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    {t : ℝ} (ht : |t| ≤ 1) :
    common t (fun x => meanAbs r H t x ^ 2) ≤
      noiseConstant r * ((H.card / width H) * (width H + |t|)^2)^2 := by
  have hd := width_pos r H hr hu hm
  have hl := lip_pos r
  have h := exp_le (a := fun _ : I => t) (fun _ => ht) (noisy_second r H ht)
  rw [exp_add,exp_const] at h
  apply h.trans
  have hv := bounded_variance (a := fun _ : I => t) (fun _ => ht) _ _ (G_grad r H hu)
  simp only [mul_pow,← mul_sum] at hv
  apply (add_le_add_left hv _).trans
  let m : ℝ := H.card
  let Z := m / width H * (width H + |t|)^2
  have hm' : 0 < m := by unfold m; exact_mod_cast card_pos.mpr hm
  have hz : m * (width H + |t|) ≤ Z := by
    unfold Z
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    nlinarith only [mul_nonneg (mul_nonneg hm'.le (abs_nonneg t))
      (show 0 ≤ width H + |t| by positivity)]
  have h₁ : |t| * m ≤ Z := by linarith only [hz,mul_nonneg hm'.le hd.le]
  have h₂ : Dsq H ≤ Z^2 := by
    rw [D_eq H hm]
    apply pow_le_pow_left₀ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg t)) hm'.le) hz
  unfold noiseConstant
  rw [add_mul,add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply add_le_add _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [← mul_pow,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (G_mean r H hu ht).trans
  change |t| * lip r * r * m ≤ lip r * r * Z
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ lip r*r by positivity)]

theorem noise_done (hr : 4 ≤ r) : NoiseBound r := by
  apply noise_of_local r hr
  have hn : 0 < noiseConstant r := by unfold noiseConstant; positivity
  have hp := tailPositive r
  refine ⟨Real.sqrt (noiseConstant r * tailConstant r),by positivity,?_⟩
  intro I _ _ H hu hm s t hs hst ht
  have hd := width_pos r H hr hu hm
  have hh := cs (a := fun _ : I => t) (fun _ => ht) (meanAbs r H t)
    (fun x => |mismatch r H s x|)
  simp only [sq_abs] at hh
  apply (noisy_joint r H ht s).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq : Real.sqrt (Dsq H) = H.card / width H * width H ^ 2 := by
    have hm' : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr hm
    calc
      _ = H.card * width H := by unfold width; field_simp
      _ = _ := by field_simp
  rw [eq]
  apply combine hd (by positivity) hn.le hp.le
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  rw [mul_assoc]
  have nn : 0 ≤ common t (fun x => mismatch r H s x ^ 2) :=
    (exp_const (fun _ : I => t) 0).symm.le.trans (exp_le (fun _ => ht) fun _ => sq_nonneg _)
  exact mul_le_mul (meanAbs_second r H hr hu hm ht) (tail r H hr hu hm s t hs hst ht)
    (mul_nonneg nn (by positivity)) (by positivity)

/-- The only external hypothesis is the equal-law short-trace saving. -/
theorem exact_of_equal (input : ∀ r, 4 ≤ r → EqualSaving r) : Statement :=
  fun r hr => reduction r hr (input r hr) (noise_done r hr) (higher_done r hr)

end ExactSplit
