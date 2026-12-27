module

public import Reduction
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace ExactSplit

def kernel (d t : ℝ) := d^2 / (d+|t|)^2

theorem kernel_cont {d : ℝ} (hd : 0 < d) : Continuous (kernel d) := by
  unfold kernel
  fun_prop (disch := intro; positivity)

theorem kernel_bound {d : ℝ} (hd : 0 < d) :
    (∫ t in (-1:ℝ)..0, kernel d t) + (∫ t in (0:ℝ)..1, kernel d t) ≤ 2*d := by
  have hk := kernel_cont hd
  have h₁ : (∫ t in (-1:ℝ)..0, kernel d t) = d^2/(d-0) - d^2/(d-(-1)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => d^2/(d-t)) _
      (hk.intervalIntegrable _ _)
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at ht
    have h : 0 < d-t := sub_pos.mpr (ht.2.trans_lt hd)
    convert (hasDerivAt_const t (d^2)).div ((hasDerivAt_id' t).const_sub d) h.ne' using 1
    unfold kernel
    rw [abs_of_nonpos ht.2]
    simp [sub_eq_add_neg]
  have h₂ : (∫ t in (0:ℝ)..1, kernel d t) = -d^2/(d+1) - -d^2/(d+0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -d^2/(d+t)) _
      (hk.intervalIntegrable _ _)
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have h : 0 < d+t := add_pos_of_pos_of_nonneg hd ht.1
    convert (hasDerivAt_const t (-d^2)).div ((hasDerivAt_id' t).const_add d) h.ne' using 1
    unfold kernel
    rw [abs_of_nonneg ht.1]
    simp
  rw [h₁,h₂,add_zero,sub_zero,sub_neg_eq_add,neg_div,neg_div,
    show d^2 / d = d by field_simp]
  linarith [show 0 ≤ d^2/(d+1) by positivity]

theorem envelope {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (F : ℝ → ℝ → ℝ) (hf : ∀ s, Continuous (F s))
    (bound : ∀ s t : ℝ, (s = -1 ∨ s = 1) → 0 ≤ s*t → |t| ≤ 1 → F s t ≤ c * kernel d t) :
    (∫ t in (-1:ℝ)..0, F (-1) t) + (∫ t in (0:ℝ)..1, F 1 t) ≤ c * (2*d) := by
  have h (a b s : ℝ) (hab : a ≤ b) (hs : s = -1 ∨ s = 1)
      (hx : ∀ t ∈ Set.Icc a b, 0 ≤ s*t ∧ |t| ≤ 1) :
      (∫ t in a..b, F s t) ≤ c * ∫ t in a..b, kernel d t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab ((hf s).intervalIntegrable a b)
      ((continuous_const.mul (kernel_cont hd)).intervalIntegrable a b)
    intro t ht
    exact bound s t hs (hx t ht).1 (hx t ht).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (kernel_bound hd) hc)
  rw [mul_add]
  apply add_le_add
  · apply h _ _ _ (by norm_num) (.inl rfl)
    rintro t ⟨l,u⟩
    rw [abs_le]
    constructor <;> try constructor
    all_goals linarith
  · apply h _ _ _ (by norm_num) (.inr rfl)
    rintro t ⟨l,u⟩
    rw [abs_le]
    constructor <;> try constructor
    all_goals linarith

/-- A fourth-power bound for the square root of the bad-event probability
absorbs quadratic growth of the L² estimate. -/
theorem localize {d c p t v : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (tail : p * (d+|t|)^4 ≤ d^4)
    (h : v ≤ c * ((d+|t|)/d)^2 * p) : v ≤ c * kernel d t := by
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold kernel
  field_simp
  linarith only [tail]

open TwoColours
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

def width := Real.sqrt (Dsq H) / H.card

theorem dpos (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty) : 0 < Dsq H := by
  obtain ⟨e,he⟩ := hm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [hu e he]; omega)
  have hd : 0 < deg H v := by
    unfold deg
    exact_mod_cast card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩⟩
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨v,mem_univ _,pow_pos hd 2⟩

def perturbed (x : Cube I) (s : ℝ) :=
  errorTerm (evenPart r H) (oddPart r H) s (curve (perturb x)) (velocity (perturb x))

def joint (s t : ℝ) := ∑ x, |perturbed r H x s t|

theorem noise_integral :
    2 * noise r H ≤ (∫ t in (-1:ℝ)..0, joint r H (-1) t) +
      (∫ t in (0:ℝ)..1, joint r H 1 t) := by
  have cont (x : Cube I) (s : ℝ) : Continuous (fun t => |perturbed r H x s t|) := by
    unfold perturbed errorTerm mass speed atom correction curve velocity
    fun_prop
  unfold joint noise
  rw [intervalIntegral.integral_finsetSum (fun x _ => (cont x (-1)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun x _ => (cont x 1).intervalIntegrable _ _),
    ← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  change 2 * |((∫ t in (-1:ℝ)..0, perturbed r H x (-1) t) +
    (∫ t in (0:ℝ)..1, perturbed r H x 1 t))/2| ≤ _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ (by norm_num)]
  exact (abs_add_le _ _).trans (add_le_add
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num))
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)))

def LocalNoise : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Family I),
    (∀ e ∈ H, e.card = r) → H.Nonempty →
    ∀ s t : ℝ, (s = -1 ∨ s = 1) → 0 ≤ s*t → |t| ≤ 1 →
      joint r H s t ≤ Fintype.card (Cube I) * (C * Real.sqrt (Dsq H)) * kernel (width H) t

def LocalHigher : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Family I),
    (∀ e ∈ H, e.card = r) → H.Nonempty → Wsq H ≤ K * scale H ^ 2 →
    ∀ s t : ℝ, (s = -1 ∨ s = 1) → 0 ≤ s*t → |t| ≤ 1 →
      higher r H s t ≤ C * scale H * kernel (width H) t

theorem noise_of_local (hr : 4 ≤ r) (h : LocalNoise r) : NoiseBound r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro I _ _ H hu hm
  have hp := dpos r H hr hu hm
  have := card_pos.mpr hm
  have hc (s : ℝ) : Continuous (joint r H s) := by
    unfold joint perturbed errorTerm mass speed atom correction curve velocity
    fun_prop
  have he := (noise_integral r H).trans
    (envelope (by unfold width; positivity) (by positivity) _ hc (h I H hu hm))
  unfold width at he
  unfold scale
  rw [show Dsq H / (H.card:ℝ) = Real.sqrt (Dsq H)^2 / H.card by rw [Real.sq_sqrt hp.le]]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem higher_of_local (hr : 4 ≤ r) (h : LocalHigher r) : HigherBound r := by
  intro K hK
  obtain ⟨C,hC,h⟩ := h K hK
  let A := 64 * (9:ℝ)^r * 4^r
  have pa : 0 < A := by unfold A; positivity
  let q := (2*A*C)⁻¹
  have pq : 0 < q := by unfold q; positivity
  refine ⟨q^2,by positivity,?_⟩
  intro I _ _ H hu hm hd hw
  have hp := dpos r H hr hu hm
  have := card_pos.mpr hm
  have hc (s : ℝ) : Continuous (higher r H s) := by
    unfold higher errorTerm area common expect mass speed atom correction curve velocity
    fun_prop
  have he : integrated r H ≤ C * scale H * (2 * width H) :=
    envelope (by unfold width; positivity) (by unfold scale; positivity) _ hc (h I H hu hm hw)
  have hq : width H ≤ q := by
    unfold width
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hp.le,mul_pow]
    exact hd
  have ps : 0 ≤ scale H := by unfold scale; positivity
  change A * integrated r H ≤ _
  calc
    _ ≤ A * (C * scale H * (2 * q)) := by
      apply mul_le_mul_of_nonneg_left (he.trans _) pa.le
      gcongr
    _ = _ := by unfold q; field_simp

end ExactSplit
