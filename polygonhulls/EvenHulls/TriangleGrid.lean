module

public import EvenHulls.Triangle
public import EvenHulls.TriangleSix

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real

theorem radius_bounds {m : ℕ} (hm : 4 ≤ m) : 0 ≤ radius m ∧ 6*radius m ≤ 4 := by
  have h : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 3/4 ≤ cos (alpha m) := by
    have hp : alpha m ≤ π/8 := by
      unfold alpha
      exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
    apply le_trans _ (cos_le_cos_of_nonneg_of_le_pi (by unfold alpha; positivity)
      (by linarith [pi_pos]) hp)
    rw [cos_pi_div_eight]
    have h₂ : 1 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have h₃ : 3/2 ≤ √(2+√2) := (le_sqrt (by norm_num) (by positivity)).2 (by linarith)
    linarith
  unfold radius
  constructor
  · exact div_nonneg (by norm_num) (by linarith)
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2*cos (alpha m))]
  linarith

theorem spoke_sq (a t : ℝ) : dot (a • unit t) (a • unit t) = a^2 := by
  simp only [dot, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith only [congrArg (fun x : ℝ => a^2*x) (sin_sq_add_cos_sq t)]

theorem det_cell_le {R : ℝ} (hr : 0 ≤ R) {m : ℕ} {t : ℝ} (u : Point)
    {p : Point} (hp : p ∈ cell m R 0 t) : det u p ≤ R*√(dot u u) := by
  let S : Set Point := {p | det u p ≤ R*√(dot u u)}
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change det u x ≤ _ at hx
    change det u y ≤ _ at hy
    change det u _ ≤ _
    have he : det u (a • x + b • y) = a*det u x + b*det u y := by
      simp [det]
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun z : ℝ => z * (R*√(dot u u))) hab]
  have hs : vertex m R 0 t '' Set.Iio (2*m) ⊆ S := by
    rintro _ ⟨j, _, rfl⟩
    let v := vertex m R 0 t j
    have hv : dot v v = R^2 := by
      simpa only [v, vertex, zero_add] using spoke_sq R (t+j*(π/m))
    have he : det u v ^2 + dot u v ^2 = dot v v * dot u u := by
      unfold dot det
      ring
    change det u v ≤ R*√(dot u u)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (dot_nonnegative u), ← hv]
    linarith only [he, sq_nonneg (dot u v)]
  exact convexHull_min hs hc hp

theorem integral_bound {a b c m : ℕ} (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Point → ℝ} {t : ℝ}
    (hf : ∀ u, ∃ p ∈ cell m (radius m) 0 t, f u ≤ det u p)
    {x y z : Point} (hx : dot x x = (a:ℝ)^2) (hy : dot y y = (b:ℝ)^2)
    (hz : dot z z = (c:ℝ)^2) :
    det (x-y) (y-z) / 2 + f (x-y) + f (y-z) + f (z-x) ≤
      √3*((↑(a+b+c) : ℝ)^2/12 + radius m*↑(a+b+c)) := by
  have hr := radius_bounds hm
  push_cast
  apply continuous_bound hx hy hz (by positivity) (by positivity) (by positivity) hr.1
  · intro u
    obtain ⟨p,hp,hu⟩ := hf u
    exact hu.trans (det_cell_le hr.1 u hp)
  · by_cases h : 4 ≤ a+b+c
    · left
      exact hr.2.trans (by exact_mod_cast h)
    right
    have h₁ : a = b := by omega
    have h₂ : b = c := by omega
    simp [h₁, h₂]

theorem dodecagon_triangle {a b c : ℕ} (hs : 5 ≤ a+b+c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Point → ℝ} {t : ℝ}
    (hf : ∀ u, ∃ p ∈ cell 6 (radius 6) 0 t, f u ≤ det u p)
    {x y z : Point} (hx : dot x x = (a:ℝ)^2) (hy : dot y y = (b:ℝ)^2)
    (hz : dot z z = (c:ℝ)^2) :
    ∃ q ∈ scores 6 (a+b+c), det (x-y) (y-z) / 2 + f (x-y) + f (y-z) + f (z-x) ≤
      base 6 * ↑(a+b+c) + q := by
  obtain ⟨q,hq,h⟩ := Six.dodecagon_bound hs
  exact ⟨q,hq,(integral_bound (by decide) ha hb hc hf hx hy hz).trans h⟩

end EvenHulls.Triangle
