module

public import Myers.ContinuumZ
public import Myers.LimitRectChord

@[expose] public section

/-! Monotone derivatives give supporting tangents on the nonnegative
half-line. Interpolating the two ends then yields each chord inequality. -/
namespace Myers.K7.Limit
open Set

private def Major (f g : ℝ → ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f y ≤ f x + g x*(y-x)

private theorem major_of_antitone (f g : ℝ → ℝ) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (ha : ∀ x y, 0 ≤ x → x ≤ y → g y ≤ g x) : Major f g := by
  have e (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) : ∃ z ∈ Ioo x y, f y - f x = g z*(y-x) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
      (hc.mono (fun _ hu => hx.trans hu.1)) (fun u hu => hd u (hx.trans_lt hu.1))
    exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩
  intro x y hx hy
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,he⟩ := e x y hx h
    linarith only [he,mul_le_mul_of_nonneg_right (ha _ _ hx hz.1.le) (sub_pos.mpr h).le]
  · simp
  · obtain ⟨z,hz,he⟩ := e y x hy h
    linarith only [he,mul_le_mul_of_nonneg_right (ha _ _ (hy.trans hz.1.le) hz.2.le)
      (sub_pos.mpr h).le]

private theorem Major.mono {f g : ℝ → ℝ} (h : Major f g) (hn : ∀ x, 0 ≤ x → 0 ≤ g x)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  linarith only [h y x (hx.trans hxy) hx,mul_nonpos_of_nonneg_of_nonpos
    (hn _ (hx.trans hxy)) (sub_nonpos.mpr hxy)]

private theorem Major.chord {f g : ℝ → ℝ} (h : Major f g) : Rect.Chord f := by
  intro x y t hx hxy ht ht'
  have hy := hx.trans hxy
  have ht0 : 0 ≤ 1-t := by linarith
  have hz : 0 ≤ Rect.mix t x y := by unfold Rect.mix;positivity
  have h1 := mul_le_mul_of_nonneg_left (h _ x hz hx) ht0
  have h2 := mul_le_mul_of_nonneg_left (h _ y hz hy) ht
  unfold Rect.mix at *
  linarith only [h1,h2]

variable (o : Bool) (s : ℕ) (hs : 0 < s) {x y : ℝ}
include hs

theorem Z0_tangent {z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Z0 o s z y ≤ Z0 o s x y + sigma0 o s y x*(z-x) := by
  refine major_of_antitone (fun v => Z0 o s v y) (sigma0 o s y)
    (Z0_cont o s hs hy) (fun _ h => Z0_deriv o s hs h hy) ?_ _ _ hx hz
  intro a b ha hab
  rw [sigma_contact o s hs ha hy,sigma_contact o s hs (ha.trans hab) hy]
  exact contact_q o s (le_max_left _ _) (rt_nonneg _ hy)
    (max_le_max le_rfl (sub_le_sub_left (rt_mono s ha hab) _))

theorem Z0_mono (hx : 0 ≤ x) (hy : 0 ≤ y) {x' : ℝ} (hxx : x ≤ x') :
    Z0 o s x y ≤ Z0 o s x' y := by
  have hn : 0 ≤ sigma0 o s y x' := by
    rw [sigma_contact o s hs (hx.trans hxx) hy]
    exact contact_nn o s (le_max_left _ _) (rt_nonneg _ hy)
  linarith only [Z0_tangent o s hs (hx.trans hxx) hy hx,
    mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hxx)]

private theorem A0_major (hy : 0 ≤ y) : Major (fun x => A0 o s x y)
    (fun x => ell0 o s x - sigma0 o s y x) := by
  simp only [A0_eq]
  refine major_of_antitone _ _ ((continuous_area s (s+o.toNat)).continuousOn.sub
    (Z0_cont o s hs hy)) ?_ ?_
  · intro x hx
    exact (area_deriv hs (by omega) hx).sub (Z0_deriv o s hs hx hy)
  · intro a b ha hab
    rw [sigma_contact o s hs ha hy,sigma_contact o s hs (ha.trans hab) hy]
    exact gap_q o s (show 0 ≤ radial s b from le_max_left _ _) (rt_nonneg _ hy)
      (max_le_max le_rfl (sub_le_sub_left (rt_mono s ha hab) _))

theorem A0_mono (hx : 0 ≤ x) (hy : 0 ≤ y) {x' : ℝ} (hxx : x ≤ x') :
    A0 o s x y ≤ A0 o s x' y := by
  refine (A0_major o s hs hy).mono ?_ hx hxx
  intro a ha
  rw [sigma_contact o s hs ha hy]
  exact sub_nonneg.mpr (contact_le o s (le_max_left _ _) (rt_nonneg _ hy))

omit hs in
theorem continuumProps (hs : 2 ≤ s) :
    Rect.Props (U0 o s) (A0 o s) (ell0 o s) (sigma0 o s) := by
  have hs' : 0 < s := by omega
  have ht : 0 < s+o.toNat := by omega
  have htU : Major (U0 o s) (ell0 o s) := fun _ _ hx hy => area_tan hs' ht hx hy
  refine ⟨fun _ _ hx hxy => area_mono hs' ht hx hxy,
    fun _ _ _ hx hxy hy => A0_mono o s hs' hx hy hxy,?_,htU.chord,
    fun _ hy => (A0_major o s hs' hy).chord,htU,?_,?_⟩
  · intro x y z hx hy hyz
    rw [A0_eq,A0_eq,Z0_swap o s x z,Z0_swap o s x y]
    exact sub_le_sub_left (Z0_mono o s hs' hy hx hyz) _
  · intro x y z hx hy hz
    rw [A0_eq,A0_eq,Z0_swap o s x y,Z0_swap o s x z]
    linarith only [Z0_tangent o s hs' hy hx hz]
  · intro x x' y hx hxx hy
    rw [sigma_contact o s hs' hy hx,sigma_contact o s hs' hy (hx.trans hxx)]
    exact contact_w o s (le_max_left _ _) (rt_nonneg _ hx) (rt_mono s hx hxx)

end Myers.K7.Limit
